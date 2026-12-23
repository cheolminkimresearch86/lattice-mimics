module
public import Revision.Free
public import Mimics.SevenDrift
@[expose] public section
noncomputable section
open Finset Real Filter MeasureTheory Mimics.Cycle
open scoped Classical
namespace Mimics.Seven
open Cuts
variable {N M L : ℕ}

theorem usable_iff_free (h : Size N M) (hl : L ≤ M) (z : Scene M (Cand N))
    (hc : Canon (grid h) z.1.1) (i : Cand N) :
    usable reserve ((exposure h hl).p z i) ↔ free7 h z i := by
  exact ⟨fun hu => (usable_free h hl z i reserve_pos hu).imp_right And.left,
    fun hf => usable_at _ (grid_sparse h) z hc i hf.1 hf.2⟩

theorem tilt_free (h : Size N M) (hl : L ≤ M) (n : ℕ) (H : ℝ)
    (z : Scene M (Cand N)) (hc : Canon (grid h) z.1.1) (i : Cand N) :
    tiltAt h hl n H reserve z i =
      if inner (grid h) (first N n) (len n) i ∧ free7 h z i
      then profile N n H (loc h n i) / 8 else 0 := by
  simp only [tiltAt, usable_iff_free h hl z hc i]

/-- Keep the explicit reserve in the supply lemma so that the tilted set is identified. -/
theorem stock_reserve {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ᶠ m in atTop,
      ∀ N, ∀ h : Size N (period m), Stock h (modes_lt ha m).le reserve c k := by
  obtain ⟨η,hη,he⟩ := twin_pos ha hp
  refine ⟨η/2048/2,decay η,by positivity,decay_pos hη,?_⟩
  filter_upwards [he] with m hm
  intro N h r l hl hr
  rw [show η/2048/2 * l = η/2048*l/2 by ring]
  exact supply_interval h (modes_lt ha m).le hη hm hl hr
end Mimics.Seven
