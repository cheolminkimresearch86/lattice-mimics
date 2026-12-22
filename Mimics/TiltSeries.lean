module

public import Mimics.AnchorPulse
public import Mimics.AnchorSeparation

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open HalfTest
variable (c : Coeff)

def scale := 2^2 * (SchwartzMap.seminorm ℝ 0 0 kernel + SchwartzMap.seminorm ℝ 2 0 kernel)

theorem scale_nn : 0 ≤ scale := by unfold scale; positivity

theorem pulse_major {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (j : ℤ) :
    |pulse (θ+j)| ≤ scale * Tail.weight j := by
  let x : ℝ := θ+j
  have h := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=2)
    (norm_nonneg x) (norm_nonneg (kernel x)) (kernel.norm_le_seminorm ℝ x)
    (by simpa using kernel.norm_pow_mul_le_seminorm ℝ 2 x :
      ‖x‖^(0+2) * ‖kernel x‖ ≤ SchwartzMap.seminorm ℝ 2 0 kernel)
  simp only [pow_zero,one_mul,Nat.cast_ofNat] at h
  have hw := Tail.point_weight x
  rw [show ⌊x⌋ = j by rw [show x = θ+j from rfl,Int.floor_add_intCast,
    Int.floor_eq_zero_iff.mpr ht,zero_add]] at hw
  exact (pulse_bound _).trans (h.trans (mul_le_mul_of_nonneg_left hw scale_nn))

def termCost (j : ℤ) := scale * Tail.weight j * size c
def ceiling := ∑' j, termCost c j
def termScore (j : ℤ) (θ : ℝ) (N : Counts) := pulse (θ+j) * base c (shift j N)
def score (θ : ℝ) (N : Counts) := ∑' j, termScore c j θ N

theorem cost_summable : Summable (termCost c) :=
  (Tail.weight_summable.mul_left scale).mul_right (size c)

theorem termCost_nn (j : ℤ) : 0 ≤ termCost c j :=
  mul_nonneg (mul_nonneg scale_nn (Tail.weight_nn _)) (size_nn _)

theorem ceiling_nn : 0 ≤ ceiling c := tsum_nonneg (termCost_nn _)

theorem termScore_bound {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (j : ℤ) (N : Counts) :
    ‖termScore c j θ N‖ ≤ termCost c j := by
  rw [Real.norm_eq_abs,termScore,abs_mul]
  exact mul_le_mul (pulse_major ht j) (base_bound c _) (abs_nonneg _)
    (mul_nonneg scale_nn (Tail.weight_nn _))

theorem termScore_meas (j : ℤ) : Measurable (Function.uncurry (termScore c j)) :=
  (pulse_cont.measurable.comp (measurable_fst.add_const (j:ℝ))).mul
    ((base_meas c).comp ((translateIndices j).measurable.comp measurable_snd))

theorem score_meas : Measurable (Function.uncurry (score c)) :=
  Measurable.tsum (fun j => termScore_meas c j)

theorem score_bound {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) (N : Counts) :
    |score c θ N| ≤ ceiling c := by
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => termScore_bound c ht j N) (cost_summable c)
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun j => termScore_bound c ht j N) (cost_summable c))

theorem score_cont (N : Counts) : ContinuousOn (fun θ => score c θ N) (Set.Ico (0:ℝ) 1) := by
  apply continuousOn_tsum (f:=fun j θ => termScore c j θ N) _
    (cost_summable c) (fun j θ ht => termScore_bound c ht j N)
  intro j
  exact ((pulse_cont.comp (continuous_id.add_const (j:ℝ))).mul continuous_const).continuousOn

theorem score_at (N : Counts) : score c 0 N = pulse 0 * base c N := by
  unfold score
  rw [tsum_eq_single 0]
  · simp [termScore,show shift 0 N = N by funext i; simp [shift]]
  · intro j hj
    simp [termScore,pulse_integer hj]

end Mimics.Coupling
