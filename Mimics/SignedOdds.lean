module

public import Mimics.OddsIdentity

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {d M : ℕ}
def signedOdds (hd : 0<d) (s x : Fin (2*d) → ℝ) := ∑ i, s i*discreteOdds hd x i
def adjOdds (hd : 0<d) (s : Fin (2*d) → ℝ) (j : Fin (2*d)) :=
  signedOdds hd s (fun k => if k=j then 1 else 0)
theorem linear_row (hd : 0<d) (i : Fin (2*d)) (x : Fin (2*d) → ℝ) :
    ∑ j, discreteOdds hd (fun k => if k=j then 1 else 0) i * x j =
    discreteOdds hd x i := by
  simp only [discreteOdds,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [mul_assoc,← mul_sum]
  simp [sub_mul,sum_sub_distrib]
theorem adjoint_sum (hd : 0<d) (s x : Fin (2*d) → ℝ) :
    ∑ j, adjOdds hd s j*x j = signedOdds hd s x := by
  simp only [adjOdds,signedOdds,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp only [mul_assoc,← mul_sum,linear_row]
theorem adjoint_bound (hd : 0<d) (s : Fin (2*d) → ℝ) :
    ∑ j, |adjOdds hd s j|^2 ≤ (2*π)^2 * ∑ i, s i^2 := by
  simp only [sq_abs]
  let y := adjOdds hd s
  have hs := sum_mul_sq_le_sq_mul_sq univ s (discreteOdds hd y)
  have he : ∑ j, y j^2 = ∑ i, s i*discreteOdds hd y i := by
    change _ = signedOdds hd s y
    rw [← adjoint_sum];simp [sq,y]
  rw [← he] at hs
  have hb := hs.trans (mul_le_mul_of_nonneg_left (sharp_convolution hd y)
    (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hn : 0 ≤ ∑ i, s i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  change ∑ j, y j^2 ≤ _
  by_cases hy : 0 < ∑ j, y j^2
  · apply le_of_mul_le_mul_left _ hy
    linarith only [hb]
  · exact (le_of_not_gt hy).trans (by positivity)
theorem signed_osc (hd : 0<d) (s : Fin (2*d) → ℝ) :
    Cover.Osc (fun j => |adjOdds hd s j|) (fun T => signedOdds hd s (bitsOf T)) := by
  have ht (T : Finset (Fin (2*d))) :
      signedOdds hd s (bitsOf T) = ∑ j ∈ T, adjOdds hd s j := by
    rw [← adjoint_sum];simp [bitsOf]
  intro T j hj
  dsimp only
  rw [ht,ht,sum_insert hj,add_sub_cancel_right]
theorem signed_mean (hd : 0<d) {L : ℕ} (hl : L≤2*d) (s : Fin (2*d) → ℝ) :
    E (prob (2*d) L) (fun T => signedOdds hd s (bitsOf T)) = 0 := by
  rw [show (fun T => signedOdds hd s (bitsOf T)) =
    (fun T => ∑ i, s i*discreteOdds hd (bitsOf T) i) from rfl]
  rw [sumE _ _ (fun i T => s i*discreteOdds hd (bitsOf T) i)]
  exact sum_eq_zero fun i _ => by rw [mulE,odds_const_mean hd hl,mul_zero]

end Mimics.Cuts
