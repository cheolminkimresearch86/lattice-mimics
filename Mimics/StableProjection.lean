module

public import Mimics.GenRows
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Matrix Mimics.FiniteLaw

def Upper (w : Weight ι) : Prop := ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → gen w univ z ≠ 0

theorem energy_pos {x z : ι → ℂ} (hx : x ≠ 0) (hz : ∀ i, 0 < (z i).im) :
    0 < (star x ⬝ᵥ diagonal z *ᵥ x).im := by
  have eq (i : ι) : (star x i * (diagonal z *ᵥ x) i).im =
      (z i).im * Complex.normSq (x i) := by
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def,
      show conj (x i) * (z i * x i) = z i * (x i * conj (x i)) by ring,
      Complex.mul_conj]
    simp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  rw [dotProduct,Complex.im_sum]
  simp_rw [eq]
  exact sum_pos' (fun i _ => mul_nonneg (hz i).le (Complex.normSq_nonneg _))
    ⟨j,mem_univ _,mul_pos (hz j) (Complex.normSq_pos.mpr hj)⟩

theorem weighted_nonsingular {K : Matrix ι ι ℂ} (hh : Kᴴ = K) (he : K * K = K)
    {z : ι → ℂ} (hz : ∀ i, 0 < (z i).im) :
    (1 - K + diagonal z * K).det ≠ 0 := by
  intro h
  obtain ⟨x,hx,hx0⟩ := exists_mulVec_eq_zero_iff.mpr h
  rw [add_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec] at hx0
  have hn : K *ᵥ x ≠ 0 := by
    intro h0
    simp [h0,hx] at hx0
  have h0 := congrArg (fun y => K *ᵥ y) hx0
  change K *ᵥ (_ + _) = K *ᵥ 0 at h0
  rw [mulVec_add,mulVec_sub,mulVec_mulVec x K K,he,sub_self,zero_add,mulVec_zero] at h0
  have hp := energy_pos hn hz
  rw [star_mulVec,hh,← dotProduct_mulVec,h0,dotProduct_zero,Complex.zero_im] at hp
  exact lt_irrefl _ hp

theorem upper_projection {κ : Type} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ}
    (hv : Vᴴ * V = 1) : Upper (weight V) := by
  intro z hz
  rw [gen_det z hv]
  exact weighted_nonsingular (isHermitian_mul_conjTranspose_self V).eq
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]) hz

end Mimics.Stable
