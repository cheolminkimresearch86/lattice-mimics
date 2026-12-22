module

public import Mimics.OddsParseval

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {d M : ℕ}
def discreteOdds (hd : 0<d) (x : Fin (2*d) → ℝ) (i : Fin (2*d)) :=
  ∑ n ∈ Ico 1 d, 2*diff (2*d) n *
    (x (residue (by omega : 0<2*d) (i.val+n+1:ℤ)) -
      x (residue (by omega : 0<2*d) (i.val-n:ℤ)))
theorem odds_split (hd : 0<d) (x : Fin (2*d) → ℂ) :
    norm2 (convOdds hd x) =
      ∑ i, discreteOdds hd (fun j => (x j).re) i ^ 2 +
      ∑ i, discreteOdds hd (fun j => (x j).im) i ^ 2 := by
  rw [norm2,← sum_add_distrib]
  apply sum_congr rfl;intro i _
  have hr : (convOdds hd x i).re = discreteOdds hd (fun j => (x j).re) i := by
    simp [convOdds,discreteOdds,Complex.re_sum,Complex.mul_re]
  have hi : (convOdds hd x i).im = discreteOdds hd (fun j => (x j).im) i := by
    simp [convOdds,discreteOdds,Complex.im_sum,Complex.mul_im]
  rw [← hr,← hi,Complex.sq_norm,Complex.normSq_apply,sq,sq]
theorem sq_split (x : Fin M → ℂ) :
    norm2 x = (∑ j, (x j).re^2) + ∑ j, (x j).im^2 := by
  simp only [norm2,← sum_add_distrib,Complex.sq_norm,Complex.normSq_apply]
  simp only [sq]
theorem sharp_convolution (hd : 0<d) (x : Fin (2*d) → ℝ) :
    ∑ i, discreteOdds hd x i ^ 2 ≤ (2*π)^2 * ∑ i, x i ^ 2 := by
  have hh := odds_bound hd (fun j => (x j : ℂ))
  rw [odds_split hd,sq_split] at hh
  have he (i : Fin (2*d)) : discreteOdds hd (fun _ => 0) i = 0 := by simp [discreteOdds]
  simpa [he] using hh
theorem optimal_convolution {C : ℝ} (hc : 0≤C)
    (h : ∀ d : ℕ, 2≤d → ∀ hd : 0<d, ∀ x : Fin (2*d) → ℝ,
     ∑ i, discreteOdds hd x i ^ 2 ≤ C^2 * ∑ i, x i ^ 2) :
    2*π ≤ C := by
  apply sharp_constant hc
  intro d hu hd x
  rw [odds_split hd,sq_split,mul_add]
  exact add_le_add (h d hu hd _) (h d hu hd _)
theorem zero_mode (hd : 0<d) (a : ℝ) (i : Fin (2*d)) :
    discreteOdds hd (fun _ => a) i = 0 := by simp [discreteOdds]

end Mimics.Cuts
