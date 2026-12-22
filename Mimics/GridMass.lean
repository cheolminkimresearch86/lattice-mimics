module

public import Mimics.RandomLabels
public import Mimics.CycleFourier

@[expose] public section
noncomputable section
namespace Mimics.Labels
open Finset Mimics.Cover Mimics.Thin Mimics.FiniteLaw
open scoped Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r L : ℕ} {w : Weight ι}

open Matrix
variable {V : Matrix ι (Fin L) ℂ}

def gridFrame (M L : ℕ) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun i k => Cycle.wave (k.val * (2 * Cycle.angle M i.val)) / (Real.sqrt L : ℂ)

theorem grid_frame {M : ℕ} (hm : 0 < M) (hl : 0 < L) :
    gridFrame M L = ((Real.sqrt ((L:ℝ)/M) : ℂ)⁻¹) • Cycle.fourier M L := by
  have hu : (Real.sqrt L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hv : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i k
  simp only [gridFrame,Cycle.fourier,Cycle.entry,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    Real.sqrt_div (Nat.cast_nonneg L),Complex.ofReal_div]
  field_simp

theorem frame_density (hv : Vᴴ * V = 1) {b : ℝ} (hb : 0 < b) (x : Fin L → ι) :
    ordered (weight V) x =
    b^L * (‖((((Real.sqrt b:ℂ)⁻¹) • V).submatrix x id).det‖^2 / L.factorial) := by
  have he : (((Real.sqrt b:ℂ)⁻¹) • V).submatrix x id =
     ((Real.sqrt b:ℂ)⁻¹) • V.submatrix x id := rfl
  rw [full_density hv,he,Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hb),mul_pow,
    ← pow_mul,mul_comm L 2,pow_mul,inv_pow,Real.sq_sqrt hb.le,inv_pow]
  field_simp

theorem grid_density {M : ℕ} (hm : 0 < M) (hl : 0 < L) (h : L ≤ M) (x : Fin L → Fin M) :
    ordered (Cycle.prob M L) x =
    ((L:ℝ)/M)^L * (‖((gridFrame M L).submatrix x id).det‖^2 / L.factorial) := by
  rw [grid_frame hm hl]
  exact frame_density (Cycle.fourier_orthogonal h hm) (by positivity) x

theorem row_density (hv : Vᴴ * V = 1) {b : ℝ} (hb : 0 < b)
    (f : Fin r → Fin L) (hf : Function.Injective f) (x : Fin r → ι) :
    ((∑ y with y ∘ f = x, ordered (weight V) y : ℝ) : ℂ) =
    (b:ℂ)^r * ((((b:ℂ)⁻¹ • (V * Vᴴ)).submatrix x x).det / (L.descFactorial r : ℂ)) := by
  have he : ((b:ℂ)⁻¹ • (V * Vᴴ)).submatrix x x =
    (b:ℂ)⁻¹ • (V * Vᴴ).submatrix x x := rfl
  have hw : Fixed (weight V) L := by simpa using fixed_projection hv
  have hc : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [arbitrary_rows hw f hf,determinant hv,he,Matrix.det_smul,Fintype.card_fin,
    Fintype.card_fin,inv_pow, ← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hc),one_mul]

end Mimics.Labels
