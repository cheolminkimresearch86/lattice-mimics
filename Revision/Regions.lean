module
public import Revision.LogMajorant
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Mimics.Endpoint.Seam
set_option maxHeartbeats 1300000
variable {x z : ℝ} {N M : ℕ} {Z : ℝ → ℝ}

theorem estimate (hm : (16:ℝ) ≤ M) (hN : (1:ℝ) ≤ N) (hM : 96*(N:ℝ) ≤ M)
    (hx : |x| ≤ M/2)
    (ht : 6*(N:ℝ) ≤ |z| → |Z z| ≤ 144*(N:ℝ)^2/|z|^2)
    (h : x-z ≠ 0) (h' : x+M-z ≠ 0) (h'' : x-M-z ≠ 0) :
    |Z z * remainder M x z| ≤ majorant N M Z x z := by
  have hp : (0:ℝ)<M := by linarith
  have hl : 0 ≤ log M := zero_le_one.trans (large_log hm)
  have ha : 0 ≤ peaks M x z := add_nonneg (add_nonneg (spike_nn one_pos h)
      (spike_nn one_pos h')) (spike_nn one_pos h'')
  have hb : 0 ≤ tails (cut M) z := by rw [tails_val];split <;> positivity
  have hc := middle_nn M z
  rw [abs_mul,majorant]
  rcases le_or_gt |z| (M/16:ℝ) with hz|hz'
  · refine le_trans (mul_le_mul_of_nonneg_left (core (Nat.cast_pos.mp hp) hx hz h)
      (abs_nonneg (Z z))) ?_
    refine le_trans ?_ (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
      (show 0 ≤ tails (cut M) z * (4608*(N:ℝ)^2*log M/√(M:ℝ)) by positivity))
      (show 0 ≤ peaks M x z * (73728*(N:ℝ)^2/M^2) by positivity))
    rcases le_total |z| (6*(N:ℝ)) with h1|h1
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp.le) (abs_nonneg _)
    · have hu : 1 < |z| := by linarith
      have hu' : 0 < |z| := by linarith
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [middle_at hu (by linarith)]
      exact (mul_le_mul_of_nonneg_right (ht h1) (by positivity)).trans
        (le_of_eq (by field_simp;ring))
  · have hz := hz'.le
    have hu : 0 < |z| := by linarith
    have hz0 := ht (by linarith)
    have hz1 : |Z z| ≤ 36864*(N:ℝ)^2/M^2 := by
      apply hz0.trans
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq := pow_le_pow_left₀ (show 0 ≤ (M:ℝ)/16 by positivity) hz 2
      linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (N:ℝ))]
    refine le_trans (mul_le_mul_of_nonneg_left (far_error hm hx hz' h h' h'') (abs_nonneg _)) ?_
    rw [mul_add]
    apply add_le_add
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [tails_val,ite_eq_left (by rw [cut_four];exact hz'),← tail_transfer hu,←sqrt_eq_rpow]
      have : 0 ≤ weight M z := zero_le_one.trans (outside_weight hm hz').1
      refine (mul_le_mul_of_nonneg_right hz0 (by positivity)).trans (le_of_eq ?_)
      unfold weight;field_simp;ring
    · exact (mul_le_mul_of_nonneg_right hz1 (by positivity)).trans (le_of_eq (by ring))
end Mimics.Endpoint.Seam
