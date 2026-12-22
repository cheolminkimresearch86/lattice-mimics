module

public import Mimics.ConnectedMean

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
variable {X : Measure Config} [IsProbabilityMeasure X] {r : ℕ} {B : ℝ}
def covCost (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :=
  4 * cost F^2 * cap g (r+r) + refCost F

theorem covCost_nn (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :
    0 ≤ covCost g F := by
  unfold covCost refCost cap
  positivity

theorem covariance (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    (h2 : AtOrder B X (r+r)) (g : Envelope B 1)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t u : ℝ) :
    (1+|t-u|)^2 * ‖∫ C, centered F t C * conj (centered F u C) ∂X‖ ≤ covCost g F := by
  obtain ⟨_,hi,he⟩ := h2 _ (joint_box hf t u)
  have hx := shared_mean hB hr h h2 g F t u hi
  rw [show (∫ C, C.factorialSum (joint F t u) ∂X) = refMean (jointTest F t u) from he] at hx
  rw [centered_covar hB hr h h2 hf]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (refMean (jointTest F t u)) _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add hx (connected_mean hr F t u)

def loc (a s : ℝ) (i : ℤ) := -(i:ℝ)*a - s
def rowCost (a : ℝ) (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :=
  ((1+a⁻¹)^2 * covCost g F) / 4

theorem rowCost_nn (a : ℝ) (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :
    0 ≤ rowCost a g F := div_nonneg (mul_nonneg (sq_nonneg _) (covCost_nn _ _)) (by norm_num)

theorem spaced_covariance {a : ℝ} (ha : 0 < a) (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B X r) (h2 : AtOrder B X (r+r)) (g : Envelope B 1)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (s : ℝ) (i j : ℤ) :
    ‖∫ C, centered F (loc a s i) C * conj (centered F (loc a s j) C) ∂X‖ ≤
      rowCost a g F * weight (i-j) := by
  have he : |loc a s i - loc a s j| = a * |((i-j:ℤ):ℝ)| := by
    rw [show loc a s i - loc a s j = -(a*((i-j:ℤ):ℝ)) by unfold loc;push_cast;ring,
      abs_neg,abs_mul,abs_of_pos ha]
  have hh : 1+|((i-j:ℤ):ℝ)| ≤ (1+a⁻¹) * (1+|loc a s i - loc a s j|) := by
    rw [he]
    nlinarith [inv_pos.mpr ha,inv_mul_cancel₀ ha.ne',
      congrArg (fun d => d * |((i-j:ℤ):ℝ)|) (inv_mul_cancel₀ ha.ne'),
      mul_nonneg ha.le (abs_nonneg ((i-j:ℤ):ℝ))]
  rw [weight,rowCost,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (covariance hB hr h h2 g hf _ _) (sq_nonneg _)

end Mimics.Alignment
