module
public import Mimics.ProjectionHits
@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s : ℕ}
set_option maxHeartbeats 1200000

/-- A single pinned row in the grid normalization has squared length L/M. -/
theorem pinned_residual (j : Fin M) (v : Fin L → ℂ) :
    residual (fourier M L ∘ (fun _ : Fin 1 => j)) v =
      (∑ k, ‖v k‖^2) - (M:ℝ)/L * ‖crossV v (fourier M L j)‖^2 := by
  simp only [residual,dropG,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_one,
    Matrix.inv_subsingleton,Matrix.diagonal_apply_eq,Ring.inverse_eq_inv]
  change (crossV v v - crossV v (fourier M L j) *
    (crossV (fourier M L j) (fourier M L j))⁻¹ * crossV (fourier M L j) v).re = _
  rw [self_cross,row_cross,cross_flip v,inv_div]
  rw [mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re,mul_comm]

/-- The factor sqrt(M/L) turns the grid row into the unit row of the text. -/
theorem normalized_mean (hm : 0 < M) (hl : L ≤ M) (v : Fin L → ℂ)
    (i : Fin t) (ht : t < L) (j : Fin M) :
    ((M:ℝ) * ∑ x : Fin t → Fin M with x i = j,
      ordered (prob M L) x * residual (fourier M L ∘ x) v) / (L-t:ℝ) =
    ((∑ k, ‖v k‖^2) - ‖(√((M:ℝ)/L):ℂ) * crossV v (fourier M L j)‖^2) / (L-1) := by
  have hs : (L:ℝ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  rw [mean_projection hm hl v i ht j,pinned_residual,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (by positivity)]
  field_simp

theorem normalized_evaluation (hm : 0 < M) (hl : L ≤ M)
    (i : Fin t) (ht : t < L) (j : Fin M) (u : ℝ) :
    ((M:ℝ)*∑ x : Fin t → Fin M with x i = j,
      ordered (prob M L) x * residual (fourier M L ∘ x) (fieldRow M L u)) /
        ((L-t:ℝ)*(L/M)) = gapPair L (u-point M L j) / (L-1) := by
  have hv := fourier_orthogonal hl hm
  have hs : (L:ℝ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  have hL : 0 < L := by omega
  change ((M:ℝ)*∑ x : Fin t → Fin M with x i = j,
      ordered (FiniteLaw.weight (fourier M L)) x *
        residual (fourier M L ∘ x) (fieldRow M L u)) / _ = _
  simp_rw [weighted_residual hv ht,← mul_sum]
  rw [mul_left_comm (M:ℝ),evaluation_probe hm hl i ht j u]
  field_simp

theorem normalized_slope (hm : 0 < M) (hl : t+s ≤ M) (i : Fin t) (hs : 0 < s)
    (j : Fin M) :
    let L := ((t+s:ℕ):ℝ)
    ((M:ℝ)*∑ x : Fin t → Fin M with x i = j, jetEnergy s x j) / ((L/M)*s) =
      π^2/3*(1-L⁻¹^2)/(L-1) := by
  rw [slope_probe hm hl i hs j]
  dsimp only
  field_simp

end Mimics.Quad
