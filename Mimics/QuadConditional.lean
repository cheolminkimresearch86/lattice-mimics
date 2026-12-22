module

public import Mimics.QuadLaw

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


open FiniteLaw

theorem poly_det (u : Fin M → ℂ) (A : Matrix (Fin s) (Fin s) ℂ) (y : Fin s → Fin M) :
    ((frame u (poly A)).submatrix y id).det = (∏ i, u (y i)) * (altDet y * A.det) := by
  have h : (frame u (poly A)).submatrix y id =
      Matrix.of fun i j => u (y i) * (vandermonde (node ∘ y) * A) i j := by
    ext i j
    simp [frame,poly,mono,Matrix.mul_apply]
  rw [h,det_mul_column (fun i => u (y i)),det_mul]; rfl

theorem poly_density {u : Fin M → ℂ} {A : Matrix (Fin s) (Fin s) ℂ}
    (ho : (frame u (poly A))ᴴ * frame u (poly A) = 1) (y : Fin s → Fin M) :
    ordered (weight (frame u (poly A))) y =
    (‖A.det‖^2 / s.factorial) * source (fun j => ‖u j‖^2) y := by
  rw [full_density ho,poly_det,norm_mul,norm_mul,norm_prod,mul_pow,mul_pow,← prod_pow]
  unfold source
  ring

theorem conditional_frame {x : Fin t → Fin M} {A : Matrix (Fin s) (Fin s) ℂ}
    {V : (Fin t → Fin M) → Fin M → ℝ} (hm : 0 < M) (hl : t+s ≤ M)
    (hv : Rule H s x (V x))
    (ho : (frame (gate x) (poly A))ᴴ * frame (gate x) (poly A) = 1)
    (y : Fin s → Fin M) :
    joint V x y = ordered (prob M (t+s)) x *
      ordered (weight (frame (amp (V x)) (poly A))) y := by
  have hn := frame_transfer (gate x) A hv.exactness hv.nn ho
  have hw : Thin.Fixed (weight (frame (amp (V x)) (poly A))) s := by
    simpa only [Fintype.card_fin] using Thin.fixed_projection hn
  have he := ordered_sum hw le_rfl
  simp_rw [poly_density hn, amp_sq hv.nn] at he
  rw [← mul_sum] at he
  rw [← target_marginal hm hl hv,poly_density hn,amp_sq hv.nn]
  simp only [joint,← mul_sum]
  calc
    _ = front s x * source (V x) y * 1 := (mul_one _).symm
    _ = _ := by rw [← he]; ring

def cond (s : ℕ) (V : (Fin t → Fin M) → Fin M → ℝ) (x : Fin t → Fin M) (y : Fin s → Fin M) :=
  joint V x y / ordered (prob M (t+s)) x

theorem conditional_law {x : Fin t → Fin M} {V : (Fin t → Fin M) → Fin M → ℝ}
    (hm : 0 < M) (hl : t+s ≤ M) (hv : Rule H s x (V x)) (hx : 0 < ordered (prob M (t+s)) x) :
    (∀ y, 0 ≤ cond s V x y) ∧ (∑ y, cond s V x y = 1) ∧
    (∀ y, joint V x y = ordered (prob M (t+s)) x * cond s V x y) ∧
    ∀ m : Fin s → ℤ, (∀ i, |m i| ≤ H) →
      ∑ y, (cond s V x y : ℂ) * test m y = ∑ y, (cond s base x y : ℂ) * test m y := by
  refine ⟨fun y => div_nonneg (joint_nn x hv.nn y) hx.le,?_,fun y =>
    (mul_div_cancel₀ _ hx.ne').symm,fun m hb => ?_⟩
  · unfold cond
    rw [← Finset.sum_div,target_marginal hm hl hv,div_self hx.ne']
  · simp only [cond,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,joint_modes hv m hb]

end Mimics.Quad
