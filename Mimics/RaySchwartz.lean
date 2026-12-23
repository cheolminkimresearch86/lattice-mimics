module
public import Mimics.RayTaper
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

open scoped ContDiff
variable {F : ℂ → ℂ}

theorem entire_deriv (hf : Differentiable ℂ F) (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k F) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem along_real (hf : Differentiable ℂ F) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => F t) = (fun t : ℝ => iteratedDeriv k F t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext t
    exact (((entire_deriv hf k) t).hasDerivAt.comp_ofReal).deriv

theorem rapid_schwartz (hf : Rapid F b) :
    ∃ f : SchwartzMap ℝ ℂ, ∀ x : ℝ, f x = F x := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => F t) :=
    (hf.1.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  refine ⟨⟨_,hs,?_⟩,fun _ => rfl⟩
  intro k n
  obtain ⟨C,hC,hb⟩ := hf.2 k
  refine ⟨(n.factorial:ℝ) * (2*(C*exp |b|)),?_⟩
  intro x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,along_real hf.1]
  have hh (z : ℂ) (hz : z ∈ Metric.sphere (x:ℂ) 1) :
      ‖F z‖ ≤ 2*(C*exp |b|) / (1+‖x‖^k) := by
    have ha := Metric.mem_sphere.mp hz
    rw [dist_eq_norm] at ha
    have him : |z.im| ≤ 1 := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,ha] using Complex.abs_im_le_norm (z-x)
    have he : b*|z.im| ≤ |b| := (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) him)
    have hx : ‖x‖ ≤ 1+‖z‖ := by
      have ht := norm_sub_norm_le (x:ℂ) z
      rw [Complex.norm_real,norm_sub_rev,ha] at ht
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx k) (norm_nonneg (F z))
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (by simp : 1 ≤ 1+‖z‖) (n:=k)) (norm_nonneg (F z))
    have h3 := (hb z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hC.le)
    nlinarith
  have bound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    one_pos hf.1.diffContOnCl hh
  rw [one_pow,div_one] at bound
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ ‖x‖^k)).trans
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ (n.factorial:ℝ) * (2*(C * exp |b|)) := by positivity
  nlinarith
end Mimics.Rays
