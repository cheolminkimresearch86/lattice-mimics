module

public import Mimics.LiftCoeff

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

open Labels
open scoped Classical

def original (M L : ℕ) (z : Fin L → Fin M) := ordered (prob M L) z

theorem original_simple (_hm : 0 < M) (_hl : L ≤ M) (z : Fin L → Fin M)
    (hz : original M L z ≠ 0) : Function.Injective z :=
  by_contra fun he => hz (ordered_repeat _ _ he)

theorem original_cap (hm : 0 < M) (hl : L ≤ M) (u : Sites r) :
    ‖gridCoeff hm (original M L) u‖ ≤ (2:ℝ)^r := by
  refine coeff_cap hm (ordered_nonneg (grid_fixed hm hl))
    (ordered_sum (grid_fixed hm hl) le_rfl) ?_ u
  intro z hz j
  rw [occ_simple z (original_simple hm hl z hz)]
  split <;> decide

theorem choices_simple {z : Fin L → Fin M} (hz : Function.Injective z) (q : Fin r → Fin M) :
    choices z q = if Function.Injective q ∧ sitesOf q ⊆ sitesOf z then 1 else 0 := by
  classical
  have he : Nonempty (Select z q) ↔ Function.Injective q ∧ sitesOf q ⊆ sitesOf z := by
    constructor
    · rintro ⟨⟨f,rfl⟩⟩
      exact ⟨hz.comp f.injective,by
        rintro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact mem_image.mpr ⟨f i,mem_univ _,rfl⟩⟩
    · rintro ⟨hi,hs⟩
      have hu (i) : ∃ j, z j = q i := by
        obtain ⟨j,_,hj⟩ := mem_image.mp (hs (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
        exact ⟨j,hj⟩
      choose f hf using hu
      exact ⟨⟨⟨f,fun i k h => hi (by rw [←hf i,←hf k,h])⟩,funext hf⟩⟩
  split
  next h =>
    let _ := he.mpr h
    have : Subsingleton (Select z q) := ⟨fun f g => Subtype.ext (Function.Embedding.ext
      fun i => hz (congrFun (f.property.trans g.property.symm) i))⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  next h =>
    have : IsEmpty (Select z q) := not_nonempty_iff.mp (mt he.mp h)
    simp [choices]

theorem original_marginal (hm : 0 < M) (hl : L ≤ M) (q : Fin r → Fin M) :
    (∑ z, original M L z * choices z q) =
      if Function.Injective q then ∑ T with sitesOf q ⊆ T, Thin.dist M L L T else 0 := by
  have he (z : Fin L → Fin M) :
      original M L z * choices z q =
        if Function.Injective q then
          (if sitesOf q ⊆ sitesOf z then original M L z else 0) else 0 := by
    by_cases hz : original M L z = 0
    · simp [hz]
    rw [choices_simple (original_simple hm hl z hz)]
    split_ifs <;> simp_all
  simp_rw [he]
  split
  next h =>
    have hi (x : Fin L → Fin M) (_ : x ∈ univ) : sitesOf x ∈ univ := mem_univ _
    rw [←sum_fiberwise_of_maps_to hi,sum_filter]
    refine sum_congr rfl fun T _ => ?_
    rw [Thin.dist,←targets]
    by_cases he : sitesOf q ⊆ T
    · rw [ite_eq_left he]
      exact sum_congr rfl fun x hx => ite_eq_left (by rw [(mem_filter.mp hx).2];exact he)
    · rw [ite_eq_right he]
      exact sum_eq_zero fun x hx => ite_eq_right (by rw [(mem_filter.mp hx).2];exact he)
  next _ => simp

end Mimics.Quad
