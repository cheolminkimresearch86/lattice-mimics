module

public import Mimics.CenterGrid

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle MeasureTheory Filter
open scoped Classical
variable {N M L : ℕ}
theorem usable_free (h : Size N M) (hl : L ≤ M) (z : Scene M (Cand N)) (i : Cand N)
    {d : ℝ} (hd : 0 < d) (hu : usable d ((exposure h hl).p z i)) :
    Eligible (grid h) z.1 i ∧ ¬ incident z.2 i ∧
    (exposure h hl).p z i = (1+exp (-force (grid h) z.1 i))⁻¹ := by
  change usable d (mobile (fugacity (grid h) z.1) z.2 i) at hu
  have he : ¬incident z.2 i := by
    intro hi;rw [mobile,ite_eq_left hi] at hu;linarith [hu.2]
  have hs : Eligible (grid h) z.1 i := by
    by_contra hn
    rw [mobile,ite_eq_right he,fugacity,ite_eq_right hn,zero_div] at hu;linarith [hu.1]
  refine ⟨hs,he,?_⟩
  change mobile (fugacity (grid h) z.1) z.2 i = _
  rw [mobile,ite_eq_right he,fugacity,ite_eq_left hs,exp_neg]
  field_simp;ring

def Stock (h : Size N M) (hl : L ≤ M) (p c k : ℝ) :=
  ∀ r l : ℕ, 2048 ≤ l → r+l ≤ 4*N+1 →
    Pr (exposure h hl).w (fun z => supply (slot h r l) p ((exposure h hl).p z) < c*l) ≤
      5*exp (-k*l)

theorem lemma_7_2 {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ p c k : ℝ, 0 < p ∧ 0 < c ∧ 0 < k ∧ ∀ᶠ m in atTop,
      ∀ N, ∀ h : Size N (period m), Stock h (modes_lt ha m).le p c k := by
  obtain ⟨η,hη,he⟩ := twin_pos ha hp
  refine ⟨floorP (η/2048/96),η/2048/4,decay η,floor_pos (by positivity),by positivity,
    decay_pos hη,?_⟩
  filter_upwards [he] with m hm
  intro N h r l hl hr
  rw [show η/2048/4 * l = η/2048*l/4 by ring]
  exact supply_interval h (modes_lt ha m).le hη hm hl hr

end Mimics.Cuts
