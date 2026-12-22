module

public import Mimics.OneBound
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace Mimics.Bounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open ProbabilityTheory Finset
variable {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} {a b : ι → ℝ}

omit [IsProbabilityMeasure μ] in
theorem sum_mem (hx : ∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i)) :
    ∀ᵐ x ∂μ, (∑ i, X i x) ∈ Icc (∑ i, a i) (∑ i, b i) := by
  filter_upwards [ae_all_iff.mpr hx] with x h
  exact ⟨sum_le_sum (fun i _ => (h i).1), sum_le_sum (fun i _ => (h i).2)⟩

theorem sum_exp_int (hm : ∀ i, AEMeasurable (X i) μ)
    (hx : ∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i)) (t : ℝ) :
    Integrable (fun x => exp (t*∑ i, X i x)) μ :=
  exp_int (Finset.aemeasurable_fun_sum _ (fun i _ => hm i)) (sum_mem hx) _

theorem independent_mgf (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hx : ∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i)) (u : ℝ) :
    (∫ x, exp (u*∑ i, X i x) ∂μ) ≤
      exp (u*(∫ x, ∑ i, X i x ∂μ) + u^2*(∑ i, (b i-a i)^2)/8) := by
  have he := hi.integral_fun_prod_comp (f := fun _ t => exp (u*t)) hm
    (fun i => by fun_prop)
  simp_rw [mul_sum (s := univ) (f := fun i => X i _) (a := u), Real.exp_sum]
  rw [he]
  have hc : u*(∫ x, ∑ i, X i x ∂μ) + u^2*(∑ i, (b i-a i)^2)/8 =
      ∑ i, (u*(∫ x, X i x ∂μ) + u^2*((b i-a i)/2)^2/2) := by
    rw [integral_finsetSum _ (fun i _ => bounded_int (hm i) (hx i)),
      mul_sum,mul_sum,Finset.sum_div, sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [hc,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => integral_nonneg (fun _ => (exp_pos _).le))
    (fun i _ => bounded_mgf (hm i) (hx i) u)

end Mimics.Bounds
