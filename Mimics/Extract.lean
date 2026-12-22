module

public import Mimics.StableProjection
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Polynomial
variable {w : Weight ι} {L t : ℕ}

def poly (w : Weight ι) (z : ι → ℂ) : ℂ[X] :=
  ∑ S, C (w S : ℂ) * ∏ i ∈ S, (C (z i) + X)

omit [Fintype ι] in
theorem factor_coeff (S : Finset ι) (z : ι → ℂ) (ht : t ≤ S.card) :
    (∏ i ∈ S, (C (z i) + X)).coeff (S.card-t) =
      ∑ T ∈ S.powersetCard t, ∏ i ∈ T, z i := by
  rw [prod_add (fun i => C (z i)) (fun _ => X) S, finsetSum_coeff,
    show S.powersetCard t = S.powerset.filter (fun T => T.card = t) by ext; simp, sum_filter]
  apply sum_congr rfl
  intro T hT
  have hu := mem_powerset.mp hT
  have hc : S.card-t = S.card-T.card ↔ T.card = t := by
    have := card_le_card hu
    omega
  rw [← map_prod,prod_const,card_sdiff_of_subset hu,coeff_C_mul_X_pow,if_congr hc rfl rfl]

theorem poly_coeff (hw : Fixed w L) (ht : t ≤ L) (z : ι → ℂ) :
    (poly w z).coeff (L-t) =
      ∑ S, (w S : ℂ) * ∑ T ∈ S.powersetCard t, ∏ i ∈ T, z i := by
  rw [poly,finsetSum_coeff]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff_C_mul]
  by_cases h : w S = 0
  · simp [h]
  · rw [← hw.rank S h,factor_coeff S z (ht.trans_eq (hw.rank S h).symm)]

theorem poly_top (hw : Fixed w L) (z : ι → ℂ) :
    (poly w z).coeff L = 1 := by
  have h := poly_coeff hw (Nat.zero_le _) z
  simpa [← Complex.ofReal_sum,hw.norm] using h

theorem extract (hw : Fixed w L) (ht : t ≤ L) (z : ι → ℂ) :
    (poly w z).coeff (L-t) = (L.choose t : ℂ) * gen (subsample w t) univ z := by
  have hc : (L.choose t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  rw [poly_coeff hw ht,gen,mul_sum]
  symm
  calc
    _ = ∑ T, ∑ S, (w S : ℂ) *
        (if T ∈ S.powersetCard t then ∏ i ∈ T, z i else 0) := by
      apply sum_congr rfl
      intro T _
      rw [subsample_weight hw]
      by_cases he : T.card = t
      · rw [ite_eq_left he,Complex.ofReal_div,Complex.ofReal_natCast,← mul_assoc,
          mul_div_cancel₀ _ hc, Complex.ofReal_sum, sum_filter,sum_mul]
        refine sum_congr rfl fun S _ => ?_
        by_cases h : T ⊆ S <;> simp [h,he]
      · simp [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sum,← sum_filter,show univ.filter (· ∈ S.powersetCard t) = S.powersetCard t by ext; simp]

omit [DecidableEq ι] in
theorem eval_poly (w : Weight ι) (z : ι → ℂ) (x : ℂ) :
    (poly w z).eval x = gen w univ (fun i => z i + x) := by
  simp [gen,poly,eval_finsetSum,eval_prod]

end Mimics.Stable
