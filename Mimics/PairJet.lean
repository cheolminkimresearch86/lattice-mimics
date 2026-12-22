module

public import Mimics.PairVolume

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

theorem denom_two (h : 1 ≤ L) :
    (L.descFactorial 2:ℂ) = ((L:ℂ)-1)*L := by
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h,Nat.cast_one,Nat.descFactorial_one]

theorem pair_jet (hL : 1 < L) (j : Fin M) :
    extra (fourier M L) (jet L j) (fun _ : Fin 1 => j) =
      π^2 * (L+1:ℝ) / (3*M^2*L) := by
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := j.isLt; omega)
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl' : (L:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hL.ne')
  apply Complex.ofReal_injective
  rw [pair_vol,row_cross,jet_self,cross_flip (jet L j) (fourier M L j),jet_cross,
    frequencyFactor,map_div₀,map_mul,map_div₀,map_mul,map_sub,map_natCast,map_one,
    map_ofNat,map_mul,Complex.conj_ofReal,Complex.conj_I,map_natCast,denom_two hL.le]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem jet_norm (hL : 0 < L) (j : Fin M) :
    ∑ k, ‖jet L j k‖^2 ≤ 4*π^2*((L:ℝ)/M) := by
  have e : ∑ k, ‖jet L j k‖^2 =
      (L*(L-1:ℝ)*(2*L-1)/6) * (2*π/L)^2 / M := by
    apply Complex.ofReal_injective
    rw [←self_cross,jet_self]; push_cast; rfl
  rw [e,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((L:ℝ)*L*(2*L)/6) * (2*π/L)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have : (1:ℝ) ≤ L := by exact_mod_cast hL
      gcongr <;> linarith
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg π]

theorem jet_total (hm : 0 < M) (hl : L ≤ M) (hL : 1 < L) (ht : t < L) :
    ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, extra (fourier M L) (jet L j) x =
      t * (π^2 * (L+1:ℝ) / (3*M*L)) := by
  rw [extra_total (fourier_orthogonal hl hm) (jet L) ht]
  simp only [pair_jet hL,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end Mimics.Quad
