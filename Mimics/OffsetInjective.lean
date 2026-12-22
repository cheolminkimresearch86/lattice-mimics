module

public import Mimics.OffsetMoments
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

theorem polynomial_zero (hν : OnUnit ν) (hf : Regular f)
    (hz : ∀ x, (∫ y, f (x+y) ∂ν) = 0) (x : ℝ) (p : Polynomial ℝ) :
    (∫ y, p.eval y * f (x+y) ∂ν) = 0 := by
  have hi (q : Polynomial ℝ) : Integrable (fun y => q.eval y * f (x+y)) ν :=
    unit_int hν (q.continuous.mul (hf.cont.comp (continuous_const.add continuous_id)))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add,add_mul]
    rw [integral_add (hi p) (hi q),hp,hq,add_zero]
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial,mul_assoc]
    rw [integral_const_mul,all_moments hν hf hz n x,mul_zero]

theorem translated_square_zero (hν : OnUnit ν) (hf : Regular f)
    (hz : ∀ x, (∫ y, f (x+y) ∂ν) = 0) (x : ℝ) :
    (∫ y, f (x+y)^2 ∂ν) = 0 := by
  have hc : Continuous (fun y => f (x+y)) := hf.cont.comp (continuous_const.add continuous_id)
  obtain ⟨C,hC⟩ := hf.bound
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let A := ∫ y, f (x+y)^2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  by_contra h
  have hp : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
  let e := A / (C+1)
  have he : 0 < e := by unfold e;positivity
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc.continuousOn e he
  have hw : ∀ᵐ y ∂ν, ‖f (x+y)^2 - p.eval y * f (x+y)‖ ≤ e*C := by
    filter_upwards [hν] with y hy
    rw [sq,← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul (hp' y ⟨hy.1,hy.2.le⟩).le (hC _) (norm_nonneg _) he.le
  have hb := norm_integral_le_of_norm_le_const hw
  have hi : Integrable (fun y => f (x+y)^2) ν := unit_int hν (hc.pow 2)
  have hj : Integrable (fun y => p.eval y * f (x+y)) ν := unit_int hν (p.continuous.mul hc)
  rw [integral_sub hi hj,polynomial_zero hν hf hz,sub_zero,probReal_univ,mul_one,
    Real.norm_of_nonneg hA] at hb
  have hu : e * (C+1) = A := div_mul_cancel₀ _ (by positivity)
  linarith

/-- A probability measure concentrated on [0,1) has injective translation
average on continuous bounded functions in L² of the real line. -/
theorem average_injective (hν : OnUnit ν) (hf : Regular f)
    (hz : ∀ x, (∫ y, f (x+y) ∂ν) = 0) (x : ℝ) : f x = 0 := by
  have hi := lift_square ν hf 1
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp only [one_mul,translated_square_zero hν hf hz,integral_zero] at he
  have h (y : ℝ) : (∫ x, f (x+y)^2) = ∫ x, f x^2 :=
    integral_add_right_eq_self (fun x => f x^2) y
  simp only [h,integral_const,probReal_univ,one_smul] at he
  apply moment_zero hf _ x
  simpa only [sq] using he.symm

end Mimics.Alignment
