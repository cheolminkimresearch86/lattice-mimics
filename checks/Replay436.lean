-- Based on Kim W17 Replay436, modified module scope for Paper I L1.
import Lean
import Lean.Replay
/-! Recheck the project's private declaration bodies against an environment
built solely from upstream imports. The input is a list of module names. -/
open Lean

def inScope (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Mimics." || s.startsWith "Work2."

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut roots : NameSet := {}
  let mut locals : NameSet := {}
  let mut required : NameSet := {}
  let mut news : Std.HashMap Name ConstantInfo := {}
  let mut safes := 0
  let mut thms := 0
  for s in args do
    let name := s.toName
    unless inScope name do throw <| IO.userError s!"Unexpected local module {name}"
    locals := locals.insert name
    let file ← findOLean name
    let mut files := #[file]
    let server := OLeanLevel.server.adjustFileName file
    if ← server.pathExists then
      files := files.push server
      let priv := OLeanLevel.private.adjustFileName file
      if ← priv.pathExists then files := files.push priv
    let parts ← readModuleDataParts files
    let some (d,_) := parts.back? | throw <| IO.userError s!"No data {name}"
    let some (hdr,_) := parts[0]? | throw <| IO.userError s!"Missing header {name}"
    for imp in hdr.imports do
      if inScope imp.module then required := required.insert imp.module
      else roots := roots.insert imp.module
    let mut count := 0
    for n in d.constNames, ci in d.constants do
      if ci.isAxiom then throw <| IO.userError s!"Unexpected axiom {n}"
      if news.contains n then
        unless news[n]! == ci do throw <| IO.userError s!"Inconsistent name {n}"
        continue
      news := news.insert n ci
      unless ci.isUnsafe || ci.isPartial do
        safes := safes+1
        count := count+1
        if ci.isTheorem then thms := thms+1
    IO.println s!"LOADED {name} safe={count}"
  for n in required.toList do
    unless locals.contains n do throw <| IO.userError s!"Missing predecessor {n}"
  let imports := roots.toList.toArray.map fun n => ({module := n} : Import)
  IO.println s!"REPLAY INPUT safe={safes} theorems={thms} skipped={news.size-safes} imports={imports.size}"
  (← IO.getStdout).flush
  let base ← importModules imports {} 0
  for n in base.header.moduleNames do
    if inScope n then throw <| IO.userError s!"Base contains local module {n}"
  let mut delta := news
  for (n,ci) in news do
    if let some old := base.find? n then
      unless old == ci do throw <| IO.userError s!"Nonidentical base collision {n}"
      IO.println s!"ALREADY_IDENTICAL {n}"
      delta := delta.erase n
      unless ci.isUnsafe || ci.isPartial do
        safes := safes-1
        if ci.isTheorem then thms := thms-1
  let checked ← base.toKernelEnv.replay delta
  for (n,ci) in news do
    unless ci.isUnsafe || ci.isPartial do
      unless (checked.find? n).isSome do throw <| IO.userError s!"Missing declaration {n}"
  IO.println s!"KERNEL REPLAY PASS safe={safes} theorems={thms} modules={locals.toList.length}"
