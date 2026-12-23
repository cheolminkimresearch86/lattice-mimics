module
public import Mimics.RayComplex
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

theorem guide_integral {g : ℝ → ℝ} (hi : Integrable g) (hab : a ≤ b)
    (z : ℂ) (y : ℝ) :
    (∫ t in a..b, g t * guide z y t) ≤ budget g * weight z y := by
  have hw := (abs_nonneg _).trans (guide_bound z y 0)
  have hh := hi.intervalIntegrable.mul_continuousOn (guide_cont z y).continuousOn (a:=a) (b:=b)
  apply (intervalIntegral.integral_mono_on hab hh (hi.norm.intervalIntegrable.mul_const (weight z y)) ?_).trans
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le hab]
    exact mul_le_mul_of_nonneg_right
      (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)) hw
  intro t _
  rw [Real.norm_eq_abs]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (guide_bound z y t) (abs_nonneg _)))

theorem upper (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1)
    (h : RayData N n K ρ S u v A) (k : ℕ) (z : ℂ) (i : ℤ) :
    evalRoots (truncation n K S u v k) (guide z i) ≤
      density N ρ * (∫ t in -v (2*k)..u (2*k), test 1 z.re i t) +
      π * density N ρ * |z.im| + (budget (adjustment N n K ρ S)+4)*weight z i := by
  have hab : -v (2*k) ≤ u (2*k) := by
    linarith [positive_radius n K,h.left.above (2*k),h.right.above (2*k)]
  have hi : Integrable (adjustment N n K ρ S) :=
    (zeta_mass (field_bdd ⟨hm.1.le,hm.2⟩ n K S)).1
  obtain ⟨g,hg,hvar⟩ := guide_var hab z i
  have hh := (abs_le.mp ((h.discrepancy k).2 _ _ (guide_cont z i) hg)).2
  simp only [sigma,add_mul] at hh
  rw [intervalIntegral.integral_add (((guide_cont z i).intervalIntegrable _ _).const_mul _)
    (hi.intervalIntegrable.mul_continuousOn (guide_cont z i).continuousOn),
    intervalIntegral.integral_const_mul] at hh
  have he : (∫ t in -v (2*k)..u (2*k), guide z i t) =
      (∫ t in -v (2*k)..u (2*k), test 1 z.re i t) +
      (∫ t in -v (2*k)..u (2*k), liftLog z.re |z.im| t) :=
    intervalIntegral.integral_add ((test_cont one_pos _ _).intervalIntegrable _ _)
      ((lift_cont _ _).intervalIntegrable _ _)
  rw [he] at hh
  have hl := mul_le_mul_of_nonneg_left (lift_area hab (abs_nonneg z.im) z.re) hm.1.le
  linarith [guide_integral hi hab z i]

theorem complex_bound (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1) (hs : S ⊆ Pattern.win n)
    (ht : S.Nonempty) (hk : 2 ≤ K) (h : RayData N n K ρ S u v A)
    (hi : i ∈ S) (z : ℂ) :
    ‖extension (rootsInside n K S) (odd u) (odd v) z‖ ≤
      line (rootsInside n K S) (odd u) (odd v) i *
      exp (π * density N ρ * |z.im| + (budget (adjustment N n K ρ S)+4)*weight z i) := by
  obtain ⟨B,hb,he⟩ := ends hm h.right h.left
  have hv := (((background one_pos z.re i hb he).const_mul (density N ρ)).add_const
    (π * density N ρ * |z.im|)).add_const ((budget (adjustment N n K ρ S)+4)*weight z i)
  have hz : Tendsto (finite n K S u v z) atTop
      (𝓝 (extension (rootsInside n K S) (odd u) (odd v) z)) :=
    tendsto_const_nhds.mul ((limit h.matched z).pow 2)
  have hx : Tendsto (partialLine n K S u v i) atTop
      (𝓝 (line (rootsInside n K S) (odd u) (odd v) i)) := partial_limit h.matched _ _
  have hh := hx.abs.mul hv.rexp
  rw [mul_zero,zero_add,abs_of_nonneg (h.nn i)] at hh
  apply le_of_tendsto_of_tendsto hz.norm hh
  filter_upwards with k
  exact (finite_le hs ht hk h hi z k).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (upper hm h k z i)) (abs_nonneg _))

def Growth (F : ℂ → ℂ) (r : ℝ) :=
  ∃ (B : ℝ) (k : ℕ), 0 < B ∧
    ∀ z : ℂ, ‖F z‖ ≤ B * (1+‖z‖)^k * exp (r*|z.im|)

theorem weight_poly (_hb : 0 ≤ b) (z : ℂ) (y : ℝ) :
    exp (b*weight z y) ≤ (1+|y|)^⌈b⌉₊ * (1+‖z‖)^(2*⌈b⌉₊) := by
  have hw := (abs_nonneg _).trans (guide_bound z y 0)
  have h1 : 1+|z.re-y|/1 ≤ (1+|y|)*(1+‖z‖) := by
    rw [div_one]
    nlinarith [abs_sub z.re y, Complex.abs_re_le_norm z,abs_nonneg y,norm_nonneg z]
  have h2 : 1+|z.im| ≤ 1+‖z‖ := by linarith [Complex.abs_im_le_norm z]
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil b) hw)).trans
  rw [exp_nat_mul,weight,exp_add,size,exp_log (by positivity),exp_log (by positivity),
    pow_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [sq,←mul_assoc]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem growth (h : Good N n K ρ S u v A) :
    Growth (extension (rootsInside n K S) (odd u) (odd v)) (π*density N ρ) := by
  obtain ⟨i,hi⟩ := h.inhabited
  let b := budget (adjustment N n K ρ S)+4
  have hb : 0 ≤ b := add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by norm_num)
  let H := line (rootsInside n K S) (odd u) (odd v) i
  have hp : 0 < H := h.data.hit i hi
  refine ⟨H*(1+|(i:ℝ)|)^⌈b⌉₊,2*⌈b⌉₊,by positivity,?_⟩
  intro z
  apply (complex_bound h.density_bounds h.inside h.inhabited h.guard h.data hi z).trans
  rw [exp_add,mul_comm (exp (π*density N ρ*|z.im|)),←mul_assoc,mul_assoc H ((1+|(i:ℝ)|)^⌈b⌉₊)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (weight_poly hb z i) hp.le) (exp_pos _).le
end Mimics.Rays
