module

public import Mimics.EnergyBill

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s : ℕ}
variable {V : Matrix (Fin M) (Fin L) ℂ}
set_option maxHeartbeats 1100000

/-- Quadratic form of the orthogonal complement, in row convention.
A singular configuration has zero sampling weight. -/
def residual (W : Fin t → Fin L → ℂ) (v : Fin L → ℂ) : ℝ :=
  (dropG W (Matrix.of (fun _ : Fin 1 => v)) 0 0).re

theorem residual_vol (W : Fin t → Fin L → ℂ) (v : Fin L → ℂ) :
    vol (pushRow W v) = vol W * residual W v := by
  let U : Matrix (Fin 1) (Fin L) ℂ := Matrix.of (fun _ => v)
  change (blockG (pushRow W (U 0))).det.re = _
  rw [free_schur,← vol_cast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem weighted_residual (hv : Vᴴ * V = 1) (ht : t < L) (v : Fin L → ℂ)
    (x : Fin t → Fin M) :
    ordered (FiniteLaw.weight V) x * residual (V ∘ x) v =
    ((L:ℝ)-t) * extra V v x := by
  have h : (L:ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  rw [←massG_grid hv,extra,massG,massG,residual_vol,
    Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub ht.le,
    ← mul_div_assoc,mul_div_mul_left _ _ h,div_mul_eq_mul_div]

/-- All directions simultaneously, by Gram volumes. This is the
unnormalized conditional identity, so even a zero row is allowed. -/
theorem residual_fiber (hv : Vᴴ * V = 1) (v : Fin L → ℂ) (i : Fin t)
    (ht : t < L) (j : Fin M) :
    ∑ x : Fin t → Fin M with x i = j, ordered (FiniteLaw.weight V) x * residual (V ∘ x) v =
      ((L:ℝ)-t)/(L-1) * (ordered (FiniteLaw.weight V) (fun _ : Fin 1 => j) *
        residual (V ∘ (fun _ : Fin 1 => j)) v) := by
  have hL : 1 < L := by have := i.isLt; omega
  have hn : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  simp_rw [weighted_residual hv ht,←mul_sum,extra_fiber hv v i ht,
    weighted_residual hv hL,Nat.cast_one]
  field_simp

theorem fourier_pin (hm : 0 < M) (hl : L ≤ M) (ho : 0 < L) (j : Fin M) :
    ordered (prob M L) (fun _ : Fin 1 => j) = 1/(M:ℝ) := by
  change ordered (FiniteLaw.weight (fourier M L)) _ = _
  rw [←massG_grid (fourier_orthogonal hl hm),massG,Nat.descFactorial_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,vol_cast,det_fin_one]
  change crossV (fourier M L j) (fourier M L j) / _ = _
  rw [row_cross]
  push_cast
  have hL : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.ne'
  have hM : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

theorem mean_projection (hm : 0 < M) (hl : L ≤ M) (v : Fin L → ℂ)
    (i : Fin t) (ht : t < L) (j : Fin M) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j, ordered (prob M L) x *
      residual (fourier M L ∘ x) v =
    ((L:ℝ)-t)/(L-1) * residual (fourier M L ∘ (fun _ : Fin 1 => j)) v := by
  have h := residual_fiber (fourier_orthogonal hl hm) v i ht j
  change ∑ x : Fin t → Fin M with x i = j, ordered (prob M L) x * _ =
    _ * (ordered (prob M L) (fun _ : Fin 1 => j) * _) at h
  rw [h,fourier_pin hm hl (by omega)]
  field_simp

/-- Specializing the operator statement in density units. -/
theorem probe_density (hm : 0 < M) (hl : L ≤ M) (v : Fin L → ℂ)
    (i : Fin t) (ht : t < L) (j : Fin M) :
    (M:ℝ) * ∑ x : Fin t → Fin M with x i = j, extra (fourier M L) v x =
      M * extra (fourier M L) v (fun _ : Fin 1 => j) := by
  have hL : 1 < L := by have := i.isLt; omega
  have h := mean_projection hm hl v i ht j
  have hv := fourier_orthogonal hl hm
  have hn : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  have hs : (L:ℝ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  have H := weighted_residual hv hL v (fun _ : Fin 1 => j)
  change ordered (prob M L) _ * _ = _ at H
  rw [fourier_pin hm hl (by omega), Nat.cast_one, one_div,inv_mul_eq_div,div_eq_iff (by positivity)] at H
  change (M:ℝ) * ∑ x : Fin t → Fin M with x i = j,
    ordered (FiniteLaw.weight (fourier M L)) x * _ = _ at h
  simp_rw [weighted_residual hv ht, ← mul_sum,H] at h
  field_simp at h
  rw [h]

end Mimics.Quad
