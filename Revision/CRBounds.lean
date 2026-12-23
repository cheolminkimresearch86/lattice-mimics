module
public import Revision.Entire
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
noncomputable section
open Real
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1100000

theorem imaginary_bound (R : ℝ) (z w : ℂ) (h : w^2 = z^2 - (R:ℂ)^2) :
    |w.im| ≤ |z.im|+|R| := by
  have h1 := norm_sub_le (z^2) ((R:ℂ)^2)
  rw [← h,norm_pow,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at h1
  have h2 := congrArg Complex.re h
  simp only [sq,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h2
  have hh : w.im^2 ≤ z.im^2+R^2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,add_sq,sq_abs,sq_abs]
  nlinarith [mul_nonneg (abs_nonneg z.im) (abs_nonneg R)]

theorem exp_bound (R γ : ℝ) (z : ℂ) :
    ‖extension R γ z‖ ≤ exp (|γ| * (|z.im|+|R|)) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-(R:ℂ)^2) (by decide : (0:ℕ) < 2)
  have he : |((γ:ℂ)*w).im| ≤ |γ| * (|z.im|+|R|) := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    exact mul_le_mul_of_nonneg_left (imaginary_bound R z w hw) (abs_nonneg _)
  rw [extension,←hw,←mul_pow,square_cos,Complex.cos,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.mul_I_re,Complex.neg_im,neg_neg,
    mul_two]
  exact add_le_add (exp_le_exp.mpr (neg_le.mp (abs_le.mp he).1))
    (exp_le_exp.mpr (abs_le.mp he).2)

theorem derivative_restriction {γ : ℝ} (hγ : 0 ≤ γ) (R : ℝ) (k : ℕ) :
    iteratedDeriv k (limit R γ) =
      fun x : ℝ => (iteratedDeriv k (extension R γ) (x:ℂ)).re := by
  induction k with
  | zero => funext x; simp [extension_real hγ]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (((Rays.entire_deriv (entire R γ) k) x).hasDerivAt.real_of_complex).deriv

theorem all_derivatives {γ : ℝ} (hγ : 0 ≤ γ) (R : ℝ) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (limit R γ) x| ≤ (k.factorial:ℝ) * exp (|γ| * (1+|R|)) := by
  have hh (z : ℂ) (hz : z ∈ Metric.sphere (x:ℂ) 1) :
      ‖extension R γ z‖ ≤ exp (|γ| * (1+|R|)) := by
    have ha := Metric.mem_sphere.mp hz
    rw [dist_eq_norm] at ha
    have him : |z.im| ≤ 1 := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,ha] using Complex.abs_im_le_norm (z-x)
    exact (exp_bound R γ z).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_left him _) (abs_nonneg _)))
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    one_pos (entire R γ).diffContOnCl hh
  rw [one_pow,div_one] at h
  rw [derivative_restriction hγ]
  exact (Complex.abs_re_le_norm _).trans h
end Mimics.Pattern.FixedRadius
