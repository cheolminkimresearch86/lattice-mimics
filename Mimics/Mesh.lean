module

public import Mimics.ShiftControl

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Config} {r : ℕ} {a B : ℝ}

def bin (n : ℕ) (z : ℝ) := ⌊z*n⌋₊
def node (a : ℝ) (n k : ℕ) := -(k:ℝ) * (a/n)

theorem bin_le {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) (n : ℕ) : bin n z ≤ n := by
  have he := Nat.floor_le (mul_nonneg hz.1 (Nat.cast_nonneg n))
  exact_mod_cast (he.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hz.2.le))

theorem node_bound (ha : 0 < a) {n k : ℕ} (hk : k ≤ n) : |node a n k| ≤ a := by
  unfold node
  rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]
  rcases n.eq_zero_or_pos with he|he
  · simp [he,ha.le]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ha.le

theorem node_step (ha : 0 < a) (n k : ℕ) :
    |node a n (k+1)-node a n k| = a/n := by
  rw [show node a n (k+1)-node a n k = -(a/n) by unfold node;push_cast;ring,
    abs_neg,abs_of_nonneg (by positivity)]

theorem phase_bound (ha : 0 < a) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    |-(a*z)| ≤ a := by
  rw [abs_neg,abs_of_nonneg (mul_nonneg ha.le hz.1)]
  exact mul_le_of_le_one_right ha.le hz.2.le

theorem node_limit (ha : 0 < a) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n => node a n (bin n z)) atTop (𝓝 (-(a*z))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat a)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : (bin n z:ℝ) ≤ z*n := Nat.floor_le (mul_nonneg hz.1 hp.le)
  have hj : z*n < (bin n z:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Real.dist_eq,abs_le,node]
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left hi ha.le,
    mul_le_mul_of_nonneg_left hj.le ha.le]

theorem mesh_L2 {C : ℝ} {n : ℕ} (hn : 0 < n) (I : Finset ℤ) (w : ℕ → ℤ → ℂ)
    (h : ∀ k ∈ range n, ∑ i ∈ I, ‖w k i‖^2 ≤ C * (a/n)^2) :
    ∑ i ∈ I, ‖∑ k ∈ range n, w k i‖^2 ≤ C * a^2 := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ∑ i ∈ I, (n:ℝ) * ∑ k ∈ range n, ‖w k i‖^2 := by
      apply sum_le_sum
      intro i _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range n) (fun k => w k i)) 2).trans ?_
      simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun k => ‖w k i‖)
    _ ≤ (n:ℝ) * ∑ _k ∈ range n, C * (a/n)^2 := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];field_simp

end Mimics.Alignment
