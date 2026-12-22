module

public import Mimics.QuadLabels
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


def harmonic (L : ℕ) (m : ℤ) (x : ℝ) := wave (2*m*angle L x)

theorem harmonic_grid (hL : 0 < L) (j : Fin M) (m : ℤ) :
    harmonic L m ((L:ℝ)/M*j.val) = mode m j := by
  simp only [harmonic,mode,tone,angle]
  push_cast
  congr 1
  field_simp

theorem harmonic_integral (hL : 0 < L) (m : ℤ) :
    (∫ x : ℝ in (0:ℝ)..(L:ℝ), harmonic L m x) = if m = 0 then (L:ℂ) else 0 := by
  split
  next h => subst m; simp [harmonic]
  next h =>
    let c := 2 * (m:ℂ) * π * Complex.I / L
    have hn : c ≠ 0 := by
      unfold c
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (by exact_mod_cast h)) (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)
        (by exact_mod_cast hL.ne')
    have hh : harmonic L m = fun x : ℝ => Complex.exp (c*x) := by
      funext x
      unfold harmonic wave angle c
      push_cast
      congr 1
      ring
    rw [hh,integral_exp_mul_complex hn]
    have hp := wave_period m
    unfold wave at hp
    push_cast at hp
    have hz : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [Complex.ofReal_natCast,show c*L = (2:ℂ)*(m*π)*Complex.I by unfold c;field_simp,hp]
    simp

theorem grid_cancel {m : ℤ} (h : |m| < (M:ℤ)) :
    ∑ j : Fin M, mode m j = if m=0 then (M:ℂ) else 0 := by
  split
  next he => subst m; simp
  next he =>
    rw [← series_cancel m (by exact_mod_cast h : |(m:ℝ)| < M) he]
    refine sum_congr rfl fun j _ => ?_
    unfold mode tone angle
    push_cast
    congr 1
    ring

theorem character_integral (hL : 0 < L) {m : ℤ} (h : |m| < (M:ℤ)) :
    ((L:ℂ)/M) * (∑ j : Fin M, harmonic L m ((L:ℝ)/M*j.val)) =
    ∫ x : ℝ in (0:ℝ)..(L:ℝ), harmonic L m x := by
  simp_rw [harmonic_grid hL,grid_cancel h,harmonic_integral hL]
  have hm : 0 < M := by have := abs_nonneg m; omega
  split <;> simp [hm.ne']

theorem circle_entry (hL : 0 < L) (h : L-1+H < M)
    {m : ℤ} (hb : |m| ≤ (H:ℤ)) (i k : Fin L) :
    ((L:ℂ)/M) * gram (fun _ : Fin M => 1) mono m i k =
    ∫ x : ℝ in (0:ℝ)..(L:ℝ), harmonic L (m+i.val+ -(k.val:ℤ)) x := by
  have hu : |m+i.val+ -(k.val:ℤ)| < (M:ℤ) := by rw [abs_le] at hb;rw [abs_lt];omega
  rw [← character_integral hL hu,mono_gram]
  simp only [sums, Complex.ofReal_one,one_mul,harmonic_grid hL,mode]

end Mimics.Quad
