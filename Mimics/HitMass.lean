module

public import Mimics.QuadContact
public import Mimics.QuadConditional

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


def pin (j : Fin M) (k : Fin M) : ℝ := if k = j then 1 else 0

def cofactor (s : ℕ) (w : Fin M → ℝ) (j : Fin M) :=
  (∑ y : Fin s → Fin M, source (fun k => w k + pin j k) y) -
  ∑ y : Fin s → Fin M, source w y

theorem pin_match {w v : Fin M → ℝ} {D : ℕ} (h : Match D w v) (j : Fin M) :
    Match D (fun k => w k + pin j k) (fun k => v k + pin j k) := by
  intro b hb
  have hh := sums_add w (pin j) 1 b
  have ht := sums_add v (pin j) 1 b
  simp only [one_mul] at hh ht
  rw [hh,ht,h _ hb]

theorem cofactor_match {w v : Fin M → ℝ} (h : Match (H+s-1) w v) (j : Fin M) :
    cofactor s w j = cofactor s v j := by
  rw [cofactor,cofactor,source_mass (pin_match h j),source_mass h]

theorem source_prod (w : Fin M → ℝ) (y : Fin s → Fin M) :
    source w y = ‖altDet y‖^2 * ∏ k ∈ sitesOf y, w k := by
  by_cases h : Function.Injective y
  · rw [source,sitesOf,prod_image h.injOn]
  · have he := not_ne_iff.mp (mt (alt_ne y).mp h)
    simp [source,he]

theorem pin_formula (w : Fin M → ℝ) (j : Fin M) (y : Fin s → Fin M) :
    (if j ∈ sitesOf y then source w y else 0) =
    w j * (source (fun k => w k + pin j k) y - source w y) := by
  by_cases hj : j ∈ sitesOf y
  · have he : (∏ k ∈ (sitesOf y).erase j, (w k + pin j k)) =
        ∏ k ∈ (sitesOf y).erase j, w k :=
      prod_congr rfl fun k hk => by simp [pin,(mem_erase.mp hk).1]
    rw [ite_eq_left hj,source_prod,source_prod,← prod_erase_mul _ w hj,
      ← prod_erase_mul _ (fun k => w k + pin j k) hj,he,show pin j j = 1 by simp [pin]]
    ring
  · have he : (∏ k ∈ sitesOf y, (w k + pin j k)) = ∏ k ∈ sitesOf y, w k :=
      prod_congr rfl fun k hk => by simp [pin,show k ≠ j from fun e => hj (e ▸ hk)]
    rw [ite_eq_right hj,source_prod,source_prod,he,sub_self,mul_zero]

theorem source_inclusion (s : ℕ) (w : Fin M → ℝ) (j : Fin M) :
    (∑ y : Fin s → Fin M with j ∈ sitesOf y, source w y) = w j * cofactor s w j := by
  rw [sum_filter,cofactor,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun y _ => pin_formula w j y

def influence (s : ℕ) (x : Fin t → Fin M) (j : Fin M) :=
  front s x * cofactor s (base x) j

theorem hit_formula {V : (Fin t → Fin M) → Fin M → ℝ} {x : Fin t → Fin M}
    (hv : Rule H s x (V x)) (j : Fin M) :
    (∑ y : Fin s → Fin M with j ∈ sitesOf y, joint V x y) = V x j * influence s x j := by
  unfold joint influence
  rw [← mul_sum,source_inclusion,← cofactor_match hv.exactness,mul_left_comm]

theorem influence_nn (s : ℕ) (x : Fin t → Fin M) (j : Fin M) :
    0 ≤ influence s x j := by
  refine mul_nonneg (by unfold front; positivity) (sub_nonneg.mpr (sum_le_sum fun y _ => ?_))
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sq_nonneg _)
    (fun i _ => le_add_of_nonneg_right (by unfold pin; split <;> norm_num))) (sq_nonneg _)

end Mimics.Quad
