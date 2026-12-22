module

public import Mimics.PairJet

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

def gapPair (L : ℕ) (d : ℝ) :=
  1 - (‖series L (angle L d)‖ / L)^2

theorem gapPair_sine (hL : 0 < L) (d : ℝ) (hd : sin (π*d/L) ≠ 0) :
    gapPair L d = 1 - (sin (π*d)/(L*sin (π*d/L)))^2 := by
  have he : (L:ℝ) * angle L d = π*d := by unfold angle;field_simp
  have hn : sin (angle L d) ≠ 0 := hd
  rw [gapPair,series_sine _ hn,norm_mul,wave_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs,he]
  unfold angle
  congr 1
  ring

theorem field_row_cross (M L : ℕ) (u v : ℝ) :
    crossV (fieldRow M L u) (fieldRow M L v) = series L (angle L (u-v)) / M := by
  have he (x : ℝ) (k : Fin L) : fieldRow M L x k = entry M (M/L*x) k.val := by
    rw [fieldRow,entry,harmonic,wave_pow]
    by_cases hm : M = 0
    · simp [hm]
    have hl : L ≠ 0 := by have := k.isLt; omega
    push_cast
    congr 3
    unfold angle
    field_simp
  by_cases hm : M = 0
  · simp [hm,fieldRow,crossV]
  have hf : (fieldRow M L u) = (fun k => entry M (M/L*u) k.val) := funext (he _)
  have hg : (fieldRow M L v) = (fun k => entry M (M/L*v) k.val) := funext (he _)
  rw [hf,hg]
  change (∑ k : Fin L, entry M (M/L*u) k.val * star (entry M (M/L*v) k.val)) = _
  rw [row_product,raw]
  congr 2
  unfold angle
  by_cases hl : L = 0
  · simp [hl]
  field_simp

theorem row_point (hL : 0 < L) (j : Fin M) :
    fieldRow M L (point M L j) = fourier M L j := by
  funext k
  rw [fieldRow,wave_at hL,mono_entry]

theorem off_grid_pair (hL : 1 < L) (j : Fin M) (u : ℝ) :
    extra (fourier M L) (fieldRow M L u) (fun _ : Fin 1 => j) =
      ((L:ℝ)/M)^2 * gapPair L (u-point M L j) / (L*(L-1)) := by
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := j.isLt; omega)
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ofReal_injective
  rw [pair_vol,← row_point (by omega : 0 < L) j,cross_flip (fieldRow M L u) (fieldRow M L (point M L j)),
    field_row_cross,field_row_cross,field_row_cross,sub_self,sub_self,show angle L 0 = 0 by
      simp [angle],series_zero,denom_two hL.le, map_div₀,map_natCast,div_mul_div_comm,
      div_mul_div_comm]
  rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,gapPair]
  push_cast
  rw [mul_comm ((L:ℂ)-1)]
  congr 1
  field_simp

end Mimics.Quad
