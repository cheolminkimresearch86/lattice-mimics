module

public import Mimics.AnyMultiplier

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {r : ℕ} {a B : ℝ}
def delta (F : SchwartzMap (Coordinates r) ℂ) (u v : ℝ) :=
  translated F (fun _ => u) - translated F (fun _ => v)

def slope (F : SchwartzMap (Coordinates r) ℂ) (a : ℝ) (k : ℕ) :=
  (1+|a|)^k * (SchwartzMap.seminorm ℝ 0 1 F + SchwartzMap.seminorm ℝ k 1 F)

theorem slope_nn (F : SchwartzMap (Coordinates r) ℂ) (a : ℝ) (k : ℕ) :
    0 ≤ slope F a k := by unfold slope; positivity

theorem slope_bound (F : SchwartzMap (Coordinates r) ℂ) (k : ℕ) (x y : Coordinates r)
    (hy : y ∈ Metric.closedBall x a) :
    ‖x‖^k * ‖fderiv ℝ F y‖ ≤ slope F a k := by
  have hh : ‖x‖ ≤ ‖y‖ + |a| := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hy
    linarith [norm_sub_norm_le x y,le_abs_self a]
  have h := F.le_seminorm ℝ k 1 y
  have h0 := F.le_seminorm ℝ 0 1 y
  rw [norm_iteratedFDeriv_one] at h
  rw [norm_iteratedFDeriv_one,pow_zero,one_mul] at h0
  unfold slope
  rcases le_total ‖y‖ 1 with he|he
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (h0.trans
      (le_add_of_nonneg_right (by positivity))) (norm_nonneg _) (by positivity)
  · have h' : ‖x‖ ≤ (1+|a|)*‖y‖ := by nlinarith [abs_nonneg a]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h' k)
      (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_left (by positivity))) (by positivity)

theorem shift_diff (x : Coordinates r) (u v : ℝ) :
    ‖shift x u - shift x v‖ ≤ |u-v| :=
  (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by simp [shift,Real.norm_eq_abs]

theorem slope_seminorm (F : SchwartzMap (Coordinates r) ℂ) (k : ℕ) {u v : ℝ}
    (hu : |u| ≤ a) (hv : |v| ≤ a) :
    SchwartzMap.seminorm ℝ k 0 (delta F u v) ≤ slope F a k * |u-v| := by
  have hn := slope_nn F a k
  refine SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity) fun x => ?_
  rw [norm_iteratedFDeriv_zero]
  change ‖x‖^k * ‖F (shift x u) - F (shift x v)‖ ≤ _
  rcases (pow_nonneg (norm_nonneg x) k).eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  have hb (y) (hy : y ∈ Metric.closedBall x a) :
      ‖fderiv ℝ F y‖ ≤ slope F a k / ‖x‖^k :=
    (le_div_iff₀' h).mpr (slope_bound F k x y hy)
  have hm (w : ℝ) (hw : |w| ≤ a) : shift x w ∈ Metric.closedBall x a := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hw)).mpr fun i => by
      simpa [shift,Real.norm_eq_abs] using hw
  have hc := (convex_closedBall x a).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => ((F.smooth 1).differentiable (by simp)) y) hb (hm v hv) (hm u hu)
  rw [← le_div_iff₀' h, mul_div_right_comm]
  exact hc.trans (mul_le_mul_of_nonneg_left (shift_diff _ _ _) (by positivity))

def speed (F : SchwartzMap (Coordinates r) ℂ) (a : ℝ) :=
  2^(2*r+2) * (slope F a 0 + slope F a (2*r+2))

theorem speed_nn (F : SchwartzMap (Coordinates r) ℂ) (a : ℝ) :
    0 ≤ speed F a := mul_nonneg (by positivity) (add_nonneg (slope_nn _ _ _) (slope_nn _ _ _))

theorem delta_cost (F : SchwartzMap (Coordinates r) ℂ) {u v : ℝ}
    (hu : |u| ≤ a) (hv : |v| ≤ a) : cost (delta F u v) ≤ speed F a * |u-v| := by
  unfold speed cost
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (slope_seminorm _ _ hu hv)
    (slope_seminorm _ _ hu hv)) (by positivity)

end Mimics.Alignment
