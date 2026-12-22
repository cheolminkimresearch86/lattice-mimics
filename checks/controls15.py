"""Independent pairs. Each wrong substitution must trigger one type diagnostic on its line."""
from pathlib import Path as P
import subprocess,re,tempfile
assert __debug__
head='''import Mimics.Correspondence15
open Mimics Mimics.Endpoint Mimics.Coupling Mimics.Cuts MeasureTheory Set
set_option maxHeartbeats 1200000
'''
cases=[
('grid','example (N : ℕ) (h : 130 ≤ N) (x : ℤ) : (∃ i : Cand (trimSize N), centerPos N i = x) ↔ 256 ∣ x ∧ -2*(N:ℤ)+4 ≤ x ∧ x ≤ 2*(N:ℤ)-4 := centers_exact h x','256 ∣','128 ∣'),
('ring','example (N i : ℕ) (d : ℝ) : ∃ k : ℕ, powerIndex N d i = 2^k := dyadic_index N i d','2^k','3^k'),
('antecedent','example (N n : ℕ) (H ρ c C : ℝ) (S : Finset ℤ) (h : Endpoint.Eligible N n H ρ c C S) : DyadicEligible N n H ρ c C S := eligible_dyadic h','DyadicEligible N n','DyadicEligible (N+1) n'),
('variation','example (N M : ℕ) (hn : (2:ℝ) ≤ N) (he : M=N^7) (x : ℝ) : Variation (-(M/2:ℝ)) (M/2) (fun z => paperLog N M (x-z)) (16*Real.log N) := paper_variation hn he x','16*Real.log','15*Real.log'),
('period','example (N M : ℕ) (hn : (2:ℝ) ≤ N) (he : M=N^7) (x : ℝ) : Variation (-(M/2:ℝ)) (M/2) (fun z => paperLog N M (x-z)) (16*Real.log N) := paper_variation hn he x','M=N^7','M=N^6'),
('shift','example (a v : ℝ) (ha : 0 < a) (J : Measure Joint) : physical ha (J.map (recut v)) = (physical ha J).map (move (-a*v)) := recut_physical ha J v','-a*v','a*v'),
('phase','example (J : Measure Joint) (v : ℝ) (h : v ∈ Ioo (0:ℝ) 1) (hj : JointLaw J) (hu : J.map Prod.fst = uniform) : (J.map (recut v)).map Prod.fst = uniform := recut_uniform h hj hu','Ioo','Icc'),
('count','example (P : Measure Counts) (J : Measure Joint) (h : J.map Prod.snd ≠ P) : J.map Prod.snd ≠ P := h','≠ P := h','= P := h'),
('implication','example (a B : ℝ) (ha : 0<a) (hb : 0<B) (hw : a*(1+B) ≤ 1) (P : Measure Counts) (hp : Sampled a P) : ∃ J : Measure Joint, calibrated ha B J ∧ J.map Prod.snd ≠ P := by obtain ⟨_,J,hj,_,_,_,hd⟩ := nonreference _ _ ha hb hw P hp; exact ⟨J,hj,hd⟩','snd ≠ P','snd = P'),
('contract','example : ClassificationGoal := classification_101',':= classification_101',':= theorem_C_dyadic'),
('convergence','example (P : Measure Counts) (Q : ℕ → Measure Counts) (h : Stability.Stable P Q) (J : Finset ℤ) (p : MvPolynomial J ℝ) : ∀ᶠ n in Filter.atTop, ∀ k : ℤ, Integrable (Stability.value (fun j : J => k+j.val) p) (Q n) := Stability.eventual_integrability h J p','∀ᶠ n in Filter.atTop','∀ n')]
with tempfile.TemporaryDirectory() as out:
 for neg in (False,True):
  f=P(out)/'Fixture.lean'
  assert all(x.count(a)==1 for _,x,a,b in cases)
  f.write_text(head+''.join((x.replace(a,b) if neg else x)+'\n' for _,x,a,b in cases))
  run=subprocess.run(['lean','-j1','-s65536',f.name],cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  print(run.stdout,end='')
  if not neg:
   assert run.returncode==0 and not run.stdout
   print('PASS all positive counterparts',len(cases))
  else:
   assert run.returncode!=0
   groups=re.split(r'(?m)^Fixture.lean:(\d+):\d+: error(?:\([^)]+\))?: ',run.stdout)
   assert not groups[0] and len(groups)==1+2*len(cases)
   for i,(name,*_) in enumerate(cases):
    line,msg=groups[2*i+1:2*i+3]
    assert int(line)==1+i+head.count('\n')
    assert re.search(r'type mismatch',msg,re.I),(name,msg[:180])
    assert not re.search('timeout|maximum recursion|unknown identifier|unexpected token|warning:',msg,re.I)
    print('PASS caught',name,'line',line)
   print('PASS new negative controls',len(cases))
