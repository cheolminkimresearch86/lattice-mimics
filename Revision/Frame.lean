module
public import Mimics.QuadConditional
public import Mathlib.Analysis.Matrix.Order
@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
namespace Mimics.Quad
open Matrix Labels FiniteLaw
variable {M t s H : ℕ} {x : Fin t → Fin M} {V : (Fin t → Fin M) → Fin M → ℝ}
set_option maxHeartbeats 1200000

/-- Normalize the columns on the right, preserving the polynomial span. -/
theorem right_normalizer (D : Matrix (Fin M) (Fin s) ℂ)
    (h : Function.Injective D.mulVec) :
    ∃ A : Matrix (Fin s) (Fin s) ℂ, IsUnit A ∧ (D*A)ᴴ * (D*A) = 1 := by
  have hp := PosDef.conjTranspose_mul_self D h
  obtain ⟨U,hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hu
  have hi := hp.isUnit
  rw [hu] at hi
  have hU := (IsUnit.mul_iff.mp hi).2
  have he := mul_nonsing_inv U ((isUnit_iff_isUnit_det _).mp hU)
  refine ⟨U⁻¹,(IsUnit.mul_iff.mp (he.symm ▸ isUnit_one : IsUnit (U * U⁻¹))).2,?_⟩
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,hu,Matrix.mul_assoc Uᴴ,he,
    Matrix.mul_one,← conjTranspose_mul,he,conjTranspose_one]

theorem frame_exists (hm : 0 < M) (hl : t+s ≤ M)
    (hx : 0 < ordered (prob M (t+s)) x) :
    ∃ A : Matrix (Fin s) (Fin s) ℂ, IsUnit A ∧
      (frame (gate x) (poly A))ᴴ * frame (gate x) (poly A) = 1 := by
  have hz := hx.ne'
  rw [← original_target hm hl] at hz
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hz
  let D := frame (gate x) (poly (1 : Matrix (Fin s) (Fin s) ℂ))
  have hmnr : (D.submatrix y id).det ≠ 0 := by
    have hn : source (base x) y ≠ 0 := right_ne_zero_of_mul hy
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    change (∏ i, ‖gate x (y i)‖^2) ≠ 0 at hb
    rw [prod_pow,← norm_prod] at hb
    unfold D
    rw [poly_det,det_one,mul_one]
    exact mul_ne_zero (fun h => hb (by rw [h,norm_zero];norm_num))
      (fun h => ha (by rw [h,norm_zero];norm_num))
  have hinj : Function.Injective D.mulVec := by
    intro u v he
    apply mulVec_injective_of_det_ne_zero hmnr
    exact funext fun i => congrFun he (y i)
  obtain ⟨A,hA,ho⟩ := right_normalizer D hinj
  have he : D*A = frame (gate x) (poly A) := by
    ext i j
    simp [D, Matrix.mul_apply, frame, poly, Matrix.one_apply, Finset.mul_sum,mul_assoc]
  rw [he] at ho
  exact ⟨A,hA,ho⟩
end Mimics.Quad
