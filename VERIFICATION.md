# Verification and reproducibility

## What the checks cover

The [frozen statements](Mimics/Targets.lean) define the reference law and the three main contracts. Mimics.classification_101 proves their conjunction. The public source tree contains all 639 Mimics modules and 46 Work2 modules. Older version references in Lean comments record the original source history. The correspondence table refers to manuscript v1.0.1.

| Check | Recorded outcome |
| --- | --- |
| [Cumulative Lean kernel replay](verification/logs/ReplayAll.log) | 685 modules, 8,485 safe declarations, 6,945 theorems, zero skipped |
| [leanchecker](verification/logs/leanchecker.log) | Default kernel accepted the common export |
| [Nanoda](verification/logs/nanoda.log) | 76,691 expanded declarations checked |
| [Con-Ron](verification/logs/conron.log) | 74,312 declarations accepted in verified mode |
| [Closure reconstruction](verification/logs/closure.log) | 3,150 roots, zero missing references, zero unassociated declarations |
| [Reader test](checks/Reader15.lean) | Dyadic input and the general phase contrast |
| [Exact application](checks/Apply15.lean) | Spacing 1/3 and bandwidth three times the reference threshold |
| [Mutation tests](verification/logs/Controls15.log) | Eleven valid examples accepted and eleven altered examples rejected |

The replay reads compiled declaration bodies against upstream imports. Two automatically generated congruence helpers already present upstream were compared for identity. The export covers the selected roots and their dependencies. Of the 8,485 local declarations, 1,626 lie outside the selected direct local paths and remain covered by replay. The export contains 74,316 serialized declarations, including four quotient primitives. Expansion of inductive packages accounts for the higher inventory count. The allowed axioms are propext, Classical.choice and Quot.sound.

The [stream digest](verification/STREAM.sha256) identifies the 660,908,691-byte uncompressed export. The repository supplies the compressed inventory, raw theorem and axiom records, checker logs, and the source for regenerating the stream. Compiler caches and checker binaries are excluded.

## Offline evidence check

Run from the extracted repository with Python 3.11 or newer, assertions enabled, and room for an 80 MB temporary file.

~~~sh
python3 scripts/verify.py
~~~

This checks file and source hashes, the pinned dependencies, 25 TeX statement digests and declaration sites, the raw theorem identifiers, and the complete export dependency graph. It reconstructs reachability for every root, compares all closure sizes and checks axiom sets. The GitHub workflow runs this check. A passing workflow reports consistency of the supplied evidence. It does not rebuild Lean.

## Rebuilding from source

Use Linux x86-64, elan, Git, Bash, Python 3.11+, gzip, GNU coreutils and a network connection for dependency setup. The toolchain file selects Lean 4.36.0. Keep the committed Lake manifest. Run in a fresh checkout.

~~~sh
lake exe cache get
lake build
lake env lean checks/Reader15.lean
lake env lean checks/Apply15.lean
~~~

To replay all project modules, regenerate the export and run the three checkers sequentially, use the following after the build.

~~~sh
lake env bash scripts/recheck.sh
~~~

The strict check expects the Linux binaries in [lock.json](lock.json) on the Lake environment PATH. It creates a new .recheck directory and stops if one already exists. Preserve or rename an earlier run before starting another one. A binary or byte mismatch is a reproducibility discrepancy that requires investigation. The recorded export used the frozen module order and the original Lean 4.36.0 build environment. Other compilation settings may affect serialization. For archival comparison all three verifiers must use the identical raw file.

The GitHub preparation check used the matched local dependencies and verified compiled modules to run the reader test and a single cumulative kernel replay. The three external checker logs are from the corresponding frozen proof export. An online build starting from empty caches was not repeated.

## Paper and numerical examples

Use a writable copy of the paper directory for builds. The TeX source is self-contained. With full TeX Live and pdfLaTeX installed, run the commands below in that copy.

~~~sh
python3 build.py
python3 vacancy.py > reproduced.txt
cmp reproduced.txt vacancy.log
~~~

The archived PDF used pdfTeX 1.40.26. Other TeX versions may change the PDF digest. The numerical calculation is separate from the classification proof.

## Scope of formalization

The proof of Theorem C uses lower mass bounds on dyadic rings. The sharp rounding bound of 16 log N holds against the adjusted density for every real observation. The classification uses the clipped comparison at integer sites. The uniform untruncated asymptotic, the almost-sure ergodic interpretation after Theorem B and the specific analytic moment radius in Proposition 9.2 remain paper arguments. A checker certifies the formal statements. The relationship of the mathematical text to those statements still calls for scholarly judgment.
