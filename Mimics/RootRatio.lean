module

public import Mimics.RootEnergy
public import Mimics.ScalarCertificates

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}
open Real Mimics.Cycle
open Quad (block block_turn block_add forward sn)
variable {E : ℝ} {T : Finset (Fin M)} {z : ℕ → ℕ}

def signed (T : Finset (Fin M)) (x : ℝ) := signLow T * mask M (low T) x

theorem signed_zero {j : Fin M} (hj : j ∉ T) : signed T j.val = 0 := by
  rw [signed,low_zero T hj,mul_zero]

theorem signed_nn (he : M%2 = 0) (j : Fin M) : 0 ≤ signed T j.val := by
  by_cases h : j ∈ T
  · exact (low_pos T he h).le
  · exact (signed_zero h).ge

theorem signed_log (he : M%2 = 0) {j : Fin M} (hj : j ∈ T) :
    log (signed T j.val) = energy (mult T) j := by
  have hz : mult T j.val = 0 := by simp [mult,(hit_fin T j).mpr hj]
  rw [←abs_of_pos (show 0 < signed T j.val from low_pos T he hj),signed,
    abs_mul,signLow,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (mask_log j hz M le_rfl).1

theorem signed_le (he : M%2 = 0) (h : Regular M (mult T) b E)
    {i : Fin M} (hi : i ∈ T) (j : Fin M) :
    signed T j.val ≤ exp (162*E*log M) * signed T i.val := by
  by_cases hj : j ∈ T
  · have hi' : 0 < signed T i.val := low_pos T he hi
    have hj' : 0 < signed T j.val := low_pos T he hj
    rw [←log_le_log_iff hj' (mul_pos (exp_pos _) hi'),
      log_mul (exp_pos _).ne' hi'.ne',log_exp,signed_log he hj,signed_log he hi]
    have hu := energy_gap h (mult_period T he)
    linarith [(abs_le.mp (hu i)).1,(abs_le.mp (hu j)).2]
  · rw [signed_zero hj];exact mul_nonneg (exp_pos _).le (signed_nn he _)

theorem degree_bound (h : Regular M (mult T) b E) :
    ((low T).length : ℝ) ≤ M*b+E := by
  have hu := (abs_le.mp (h M le_rfl)).2
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hu
  simp only [low,root_length,Scalar.tally,zero_add,Nat.cast_sum]
  linarith

theorem signed_res (he : M%2 = 0) (hm : 0 < M) (j : ℤ) :
    signed T j = signed T (residue hm j).val := by
  obtain ⟨_,_,_,_,_,_,_,_,hp,_⟩ := root_lists T he hm
  have h := hp.zsmul (j / (M:ℤ)) (residue hm j).val
  rw [zsmul_eq_mul,residue_add] at h
  exact congrArg (signLow T * ·) h

end Mimics.Pattern
