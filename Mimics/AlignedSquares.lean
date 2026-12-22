module

public import Mimics.Recenter

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {J : Measure Joint} [IsProbabilityMeasure J]
  {ha : 0 < a}

def alignCost (a : ℝ) (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :=
  prefactor a g r * speed F a ^ 2 * a^2

theorem aligned_finite (d : Frame B r J (seen ha)) (hj : unitPh J) (g : Envelope B 1)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (s : ℝ) (I : Finset ℤ) :
    ∑ i ∈ I, ‖defect ha J F (loc a s i)‖^2 ≤ alignCost a g F := by
  refine le_of_tendsto (tendsto_finsetSum I (fun i _ => (path_limit d hj hf (loc a s i)).norm.pow 2)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact d.path_bound ha measurable_fst g hf s I hn

theorem aligned_squares (d : Frame B r J (seen ha)) (hj : unitPh J) (g : Envelope B 1)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (s : ℝ) :
    Summable (fun i => ‖defect ha J F (loc a s i)‖^2) ∧
    (∑' i, ‖defect ha J F (loc a s i)‖^2) ≤ alignCost a g F := by
  have hh := summable_of_sum_le (fun _ => sq_nonneg _) (aligned_finite d hj g hf s)
  exact ⟨hh,hh.tsum_le_of_sum_le (aligned_finite d hj g hf s)⟩

theorem defect_continuous (d : Frame B r J (seen ha)) (hj : unitPh J)
    (F : SchwartzMap (Coordinates r) ℂ) : Continuous (defect ha J F) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold defect
  refine ContinuousAt.sub ?_ continuousAt_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  let b := 1+a
  have he := (((tendsto_id (α := ℝ) (x := 𝓝 t)).sub (tendsto_const_nhds (x := t))).abs.const_mul
    (speed F b)).mul_const (∫ p, loadAt r t (seen ha p) ∂J)
  rw [sub_self,abs_zero,mul_zero,zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with u hu
  rw [dist_eq_norm,← integral_sub (base_int d hj F u) (base_int d hj F t)]
  change _ ≤ speed F b * |u-t| * ∫ p, loadAt r t (seen ha p) ∂J
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((d.load t).const_mul _)
  filter_upwards [d.ready,d.finite t,hj] with p hp ht hz
  have hu' : |u-t| < 1 := by simpa [Real.dist_eq] using hu
  have hv := phase_bound ha hz
  have hx : |u-t + -(a*p.1)| ≤ b := (abs_add_le _ _).trans (add_le_add hu'.le hv)
  have hy := stat_lipschitz hp F t ht hx (hv.trans (by unfold b;linarith))
  rw [show t+(u-t + -(a*p.1)) = u+ -(a*p.1) by ring,add_sub_cancel_right] at hy
  rw [recenter_eval,recenter_eval]
  exact hy

end Mimics.Alignment
