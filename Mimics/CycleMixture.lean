module

public import Mimics.BlockField

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
open Mimics.Cycle
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M L : ℕ} (G : Blocks ι M)
omit [DecidableEq ι] in
theorem gibbs_zero (T : Finset (Fin M)) (x : ι → Bool) (h : ¬ Live G T x) :
    gibbs (fugacity G T) (bondRate G) x = 0 := by
  unfold Live at h
  push Not at h
  obtain ⟨i,h1,h2⟩ := h
  rw [gibbs,prod_eq_zero (mem_univ i) (by simp [fac,h1,fugacity,h2]),zero_mul]

theorem orbit_E (hm : 0 < M) (hl : L ≤ M)
    (F : Finset (Fin M) → (ι → Bool) → ℝ) :
    E (anchor G L) (fun T => E (gibbs (fugacity G T) (bondRate G)) (F T)) =
    E (prob M L) (fun U => F (cold G U) (orient G U)) := by
  let key := fun U => (cold G U,orient G U)
  rw [E,E]
  conv_rhs => rw [← sum_fiberwise univ key,Fintype.sum_prod_type]
  refine sum_congr rfl fun T _ => ?_
  dsimp only [E]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  by_cases h : Canon G T ∧ Live G T x
  · have he : univ.filter (fun U => key U = (T,x)) = {turn G T x} := by
      ext U
      simp only [key,mem_filter,mem_univ,true_and,Prod.mk.injEq,mem_singleton]
      constructor
      · rintro ⟨rfl,rfl⟩;exact (twice G U (orient G U)).symm
      · rintro rfl;exact (warm G T x h.1 h.2).symm
    rw [he,sum_singleton,anchor,ite_eq_left h.1,factor_prob G T x hm hl h.1 h.2,
      (warm G T x h.1 h.2).1,(warm G T x h.1 h.2).2]
  · have he : univ.filter (fun U => key U = (T,x)) = ∅ := by
      ext U
      simp only [key,mem_filter,mem_univ,true_and,Prod.mk.injEq,notMem_empty,iff_false]
      rintro ⟨rfl,rfl⟩
      exact h ⟨cold_canon G U,live_cold G U⟩
    rw [he,sum_empty]
    by_cases hh : Canon G T
    · rw [gibbs_zero G T x (fun hx => h ⟨hh,hx⟩),mul_zero,zero_mul]
    · simp [anchor,hh]

theorem orbit_gives (hm : 0 < M) (hl : L ≤ M) :
    Gives (prob M L) (anchor G L) (fugacity G) (bondRate G) (turn G) := by
  intro F
  rw [orbit_E G hm hl (fun T x => F (turn G T x))]
  simp only [cold,twice]

def cycleExposure (hm : 0 < M) (hl : L ≤ M) (hj : ∀ e, 0 ≤ bondRate G e) :=
  bond_exposure (prob_law hm hl) (fun T => by
    unfold anchor; split; exact (prob_law hm hl).nn _; exact le_rfl)
    (fugacity_nn G) hj (orbit_gives G hm hl)

theorem expand_joint (hm : 0 < M) (hl : L ≤ M) (hj : ∀ e, 0 ≤ bondRate G e)
    (F : Finset (Fin M) → (ι → Bool) → Bonds ι → ℝ) :
    E (base (cycleExposure G hm hl hj)) (fun z => F z.1.1 z.2 z.1.2) =
    E (prob M L) (fun U => E (trials (bonds (bondRate G) (orient G U)))
        (F (cold G U) (orient G U))) := by
  rw [base,mixE]
  exact (expand_E (fugacity_nn G) hj (anchor G L) F).trans
    (orbit_E G hm hl (fun T x => E (trials (bonds (bondRate G) x)) (F T x)))

end Mimics.Cuts
