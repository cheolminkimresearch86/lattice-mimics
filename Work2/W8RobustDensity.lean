module

public import Work2.W8Positive
public import Work2.W8CutoffFourier
public import Work2.W8RobustGram
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! Sine determinantal densities are nonnegative and at most one at
every order. The Gram form is the square of a finite Fourier field on the
unit frequency interval. The eigenvalues have mean one. -/
open MeasureTheory Set Matrix
open scoped BigOperators
namespace Work2.W8
noncomputable section

def G {n : ℕ} (x : Model.Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => sineKernel (x i - x j)

theorem sinc_gram_psd {n : ℕ} (x : Model.Coordinates n) : (G x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    change sineKernel (x j - x i) = sineKernel (x i - x j)
    rw [←neg_sub (x i) (x j),sineKernel_neg]
  intro a
  let b := Cutoffs.box (1/2)
  have hw (u : ℝ) : inverseWeight b u = (sineKernel u:ℂ) := by
    rw [←Cutoffs.inverse_halfbox]
    simp only [inverseWeight,Cutoffs.inverse,b,mul_comm]
  have h := finite_square Finset.univ x a (Cutoffs.box_integrable (1/2))
  change ((∫ ξ, b ξ*‖field Finset.univ x a ξ‖^2 : ℝ):ℂ) = _ at h
  change ((∫ ξ, b ξ*‖field Finset.univ x a ξ‖^2 : ℝ):ℂ) =
    ∑ i,∑ j,(a i:ℂ)*a j*inverseWeight b (x j-x i) at h
  simp only [hw] at h
  have hr : (∫ ξ, b ξ*‖field Finset.univ x a ξ‖^2 : ℝ) =
    ∑ i,∑ j,a i*a j*sineKernel (x j-x i) := by exact_mod_cast h
  change 0 ≤ ∑ i,a i*(∑ j,G x i j*a j)
  simp only [Finset.mul_sum]
  calc
    0 ≤ ∫ ξ, b ξ*‖field Finset.univ x a ξ‖^2 := integral_nonneg fun ξ => mul_nonneg (Cutoffs.box_nonneg _ _) (sq_nonneg _)
    _ = _ := hr
    _ = _ := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      dsimp [G]
      rw [←neg_sub (x i) (x j),sineKernel_neg]; ring

theorem abs_sineDensity_le_one {n : ℕ} (x : Model.Coordinates n) : |Model.sineDensity x| ≤ 1 := by
  let A := G x
  have hp : A.PosSemidef := sinc_gram_psd x
  let e := hp.isHermitian.eigenvalues
  have he (i) : 0≤e i := hp.eigenvalues_nonneg _
  have htrace : A.trace = (∑ i,e i) := hp.isHermitian.trace_eq_sum_eigenvalues
  have htt : A.trace = n := by simp [Matrix.trace,A,G]
  have hz : (∑ i, (e i-1))=0 := by simp [Finset.sum_sub_distrib,←htrace,htt]
  change |A.det| ≤ _
  rw [hp.isHermitian.det_eq_prod_eigenvalues]
  change |∏ i,e i| ≤ _
  rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => he i))]
  calc
    _ ≤ ∏ i,Real.exp (e i-1) := Finset.prod_le_prod₀ (fun i _ => he i)
      (fun i _ => by linarith [Real.add_one_le_exp (e i-1)])
    _ = _ := by rw [←Real.exp_sum,hz,Real.exp_zero]

#print axioms sinc_gram_psd
#print axioms abs_sineDensity_le_one
end
end Work2.W8
