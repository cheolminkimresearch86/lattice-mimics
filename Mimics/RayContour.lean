module
public import Mimics.RaySchwartz
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

open scoped FourierTransform
open Complex (I)
variable {F : ℂ → ℂ} {C : ℝ}

def twist (F : ℂ → ℂ) (w : ℝ) (z : ℂ) := osc (-w) z * F z
def strip (b w y : ℝ) := exp ((2*π*w)*y+b*|y|)

theorem twist_bound (h : ∀ z : ℂ, (1+‖z‖)^2 * ‖F z‖ ≤ C*exp (b*|z.im|))
    (w x y : ℝ) :
    ‖twist F w (x+y*I)‖ ≤ C * strip b w y * (1+x^2)⁻¹ := by
  let z : ℂ := x+y*I
  have he : z.im = y := by simp [z]
  have hx : |x| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hh := h z
  rw [he] at hh
  have hs : 1+x^2 ≤ (1+‖z‖)^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have ht := (mul_le_mul_of_nonneg_right hs (norm_nonneg (F z))).trans hh
  change ‖twist F w z‖ ≤ _
  rw [twist,norm_mul,osc_norm,he,strip,exp_add,show -(2*π*(-w)) = 2*π*w by ring]
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_trans _ (show exp (2*π*w*y) * (C * exp (b*|y|)) ≤ _ from le_of_eq (by ring))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht (exp_pos _).le)

theorem horizontal (hf : Differentiable ℂ F)
    (h : ∀ z : ℂ, (1+‖z‖)^2 * ‖F z‖ ≤ C*exp (b*|z.im|)) (w y : ℝ) :
    Integrable (fun x : ℝ => twist F w (x+y*I)) ∧
    ‖∫ x : ℝ, twist F w (x+y*I)‖ ≤ C * strip b w y * π := by
  have hm := integrable_inv_one_add_sq.const_mul (C*strip b w y)
  have hc : Continuous (fun x : ℝ => twist F w (x+y*I)) := by
    have := hf.continuous
    unfold twist osc freq
    fun_prop
  have hi := hm.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => twist_bound h w x y)
  refine ⟨hi,?_⟩
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono hi.norm hm (fun x => twist_bound h w x y)).trans
  rw [integral_const_mul,integral_univ_inv_one_add_sq]

theorem vertical (hC : 0 < C) (h : ∀ z : ℂ, (1+‖z‖)^2 * ‖F z‖ ≤ C * exp (b*|z.im|))
    (w y : ℝ) (s : ℝ → ℝ) (hs : ∀ x, s x ^ 2 = x^2) :
    Tendsto (fun x => ∫ t in (0:ℝ)..y, twist F w ((s x:ℂ)+t*I)) atTop (𝓝 0) := by
  let D := C * exp ((|2*π*w|+|b|)*|y|)
  have ht : Tendsto (fun x : ℝ => (1+x^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hv := (ht.const_mul D).mul_const |y-0|
  rw [mul_zero,zero_mul] at hv
  apply squeeze_zero_norm _ hv
  intro r
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ha : |t| ≤ |y| := by
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1,h2⟩|⟨h1,h2⟩
    · simpa using abs_le_max_abs_abs h1 h2
    · simpa using abs_le_max_abs_abs h1 h2
  apply (twist_bound h w (s r) t).trans
  rw [hs]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) hC.le) (by positivity)
  rw [add_mul]
  have h1 := le_abs_self ((2*π*w)*t)
  rw [abs_mul] at h1
  exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _)))
    (mul_le_mul (le_abs_self _) ha (abs_nonneg _) (abs_nonneg _))

theorem shift (hf : Differentiable ℂ F) (hC : 0 < C)
    (h : ∀ z : ℂ, (1+‖z‖)^2 * ‖F z‖ ≤ C * exp (b*|z.im|)) (w y : ℝ) :
    (∫ x : ℝ, twist F w (x+0*I)) = ∫ x : ℝ, twist F w (x+y*I) := by
  have hd : Differentiable ℂ (twist F w) :=
    by unfold twist osc;fun_prop
  have h1 (v : ℝ) := intervalIntegral_tendsto_integral (horizontal hf h w v).1
    tendsto_neg_atTop_atBot (tendsto_id (x:=atTop))
  have h2 := (vertical hC h w y id (fun _ => rfl)).const_smul I
  have h3 := (vertical hC h w y Neg.neg (fun x => by simp)).const_smul I
  have ht := (((h1 0).sub (h1 y)).add h2).sub h3
  have he : (fun r : ℝ => ((∫ x in -r..r, twist F w (x+((0:ℝ):ℂ)*I)) -
      (∫ x in -r..r, twist F w (x+y*I)) + I • (∫ t in (0:ℝ)..y, twist F w (r+t*I))) -
      I • (∫ t in (0:ℝ)..y, twist F w ((-r:ℝ)+t*I))) = fun _ => (0:ℂ) := by
    funext r
    simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn (twist F w)
      (↑(-r:ℝ)) (r+y*I) hd.differentiableOn
  have hh := tendsto_nhds_unique ht (he.symm ▸ (tendsto_const_nhds (x:=(0:ℂ)) (f:=atTop)))
  simpa [sub_eq_zero] using hh
end Mimics.Rays
