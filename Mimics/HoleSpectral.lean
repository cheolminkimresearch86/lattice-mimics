module

public import Mimics.HoleIntegral

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem gram_det (h : A.PosSemidef) (ht : ∀ i, (A i i).re ≤ 1) :
    ‖A.det‖ ≤ 1 := by
  let e := h.isHermitian.eigenvalues
  have he (i : ι) : 0 ≤ e i := h.eigenvalues_nonneg _
  have hr : A.trace.re = ∑ i, e i := by
    rw [h.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
    rfl
  have hs : (∑ i, (e i-1)) ≤ 0 := by
    rw [sum_sub_distrib,← hr,Matrix.trace,Complex.re_sum,sub_nonpos]
    exact sum_le_sum fun i _ => ht i
  rw [h.isHermitian.det_eq_prod_eigenvalues,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (g := fun i => Real.exp (e i - 1)) ?_).trans ?_
  · intro i _
    change ‖(e i : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (he i)]
    linarith [Real.add_one_le_exp (e i-1)]
  · rw [← Real.exp_sum]
    exact Real.exp_le_one_iff.mpr hs


theorem diag_barrier (h : A.IsHermitian) {T : ℝ} (ht : 0 < T)
    (hn : ∀ t : ℝ, 0 ≤ t → t ≤ T → (1 + (t:ℂ) • A).det ≠ 0) (i : ι) :
    0 ≤ 1 + T * (A i i).re := by
  let D := fun j => (h.eigenvalues j : ℂ)
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hs (t : ℝ) : 1 + (t:ℂ) • A =
      U * diagonal (fun j => 1 + (t:ℂ) * D j) * Uᴴ := by
    have he : A = U * diagonal D * Uᴴ := h.spectral_theorem
    rw [he,← Matrix.diagonal_add,Matrix.diagonal_one,
        show (fun j => (t:ℂ) * D j) = (t:ℂ) • D by rfl,Matrix.diagonal_smul,
        Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hu,Matrix.mul_smul,Matrix.smul_mul]
  have hp : (diagonal (fun j => 1 + (T:ℂ) * D j)).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro j
    have h0 : 0 ≤ 1 + T * h.eigenvalues j := by
      by_contra! hbad
      have hneg : h.eigenvalues j < 0 := by nlinarith
      have ht' : 0 < -h.eigenvalues j := neg_pos.mpr hneg
      apply hn (1 / -h.eigenvalues j) (by positivity) ((div_le_iff₀ ht').mpr (by linarith))
      rw [hs,det_mul,det_mul,det_diagonal,prod_eq_zero (mem_univ j),mul_zero,zero_mul]
      change 1 + ((1 / -h.eigenvalues j : ℝ) : ℂ) * (h.eigenvalues j : ℂ) = 0
      have hh : 1 + 1 / -h.eigenvalues j * h.eigenvalues j = 0 := by
        rw [div_mul_eq_mul_div,mul_div_assoc,div_neg,div_self hneg.ne]
        ring
      exact_mod_cast hh
    simpa [Complex.nonneg_iff,D] using h0
  have hh : (1 + (T:ℂ) • A).PosSemidef := by rw [hs];exact hp.mul_mul_conjTranspose_same U
  simpa [Matrix.add_apply, Matrix.smul_apply] using (Complex.nonneg_iff.mp (hh.diag_nonneg (i:=i))).1

end Mimics.Hole
