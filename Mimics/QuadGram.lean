module

public import Mimics.QuadNodes

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


variable {w v : Fin M → ℝ} {m : ℤ}

def mono (j : Fin M) (k : Fin s) := node j ^ k.val

def gram (w : Fin M → ℝ) (F : Fin M → Fin s → ℂ) (m : ℤ) (i k : Fin s) : ℂ :=
  ∑ j, (w j:ℂ) * mode m j * F j i * conj (F j k)

theorem mono_gram (w : Fin M → ℝ) (m : ℤ) (i k : Fin s) :
    gram w mono m i k = sums w (m+i.val+ -(k.val:ℤ)) := by
  unfold gram sums
  refine sum_congr rfl fun j _ => ?_
  change _ = (w j:ℂ) * mode _ j
  rw [mode_add,mode_neg,mode_add,mode_nat,mode_nat,mono,mono,mul_assoc,mul_assoc,mul_assoc]

theorem mono_match (h : Match (H+s-1) w v) (hm : |m| ≤ H) (i k : Fin s) :
    gram w mono m i k = gram v mono m i k := by
  rw [mono_gram,mono_gram]
  apply h
  rw [abs_le] at hm ⊢
  omega

def poly (A : Matrix (Fin s) (Fin s) ℂ) (j : Fin M) (i : Fin s) :=
  ∑ k, mono j k * A k i

theorem poly_gram (w : Fin M → ℝ) (A : Matrix (Fin s) (Fin s) ℂ) (m : ℤ) (i k : Fin s) :
    gram w (poly A) m i k =
    ∑ u, ∑ r, gram w mono m u r * (A u i * conj (A r k)) := by
  unfold gram poly
  simp only [map_sum,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  ring

theorem poly_match (h : Match (H+s-1) w v) (A : Matrix (Fin s) (Fin s) ℂ)
    (hm : |m| ≤ H) (i k : Fin s) :
    gram w (poly A) m i k = gram v (poly A) m i k := by
  rw [poly_gram,poly_gram]
  simp_rw [mono_match h hm]

def frame (u : Fin M → ℂ) (F : Fin M → Fin s → ℂ) : Matrix (Fin M) (Fin s) ℂ :=
  .of fun j i => u j * F j i

theorem frame_entry (u : Fin M → ℂ) (F : Fin M → Fin s → ℂ) (i k : Fin s) :
    ((frame u F)ᴴ * frame u F) i k = gram (fun j => ‖u j‖^2) F 0 k i := by
  rw [Matrix.mul_apply,gram]
  refine sum_congr rfl fun j _ => ?_
  simp only [frame,of_apply,conjTranspose_apply,Complex.star_def,map_mul,mode_zero,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

def amp (v : Fin M → ℝ) (j : Fin M) := (↑(√(v j)) : ℂ)

theorem amp_sq (hv : ∀ j, 0 ≤ v j) : (fun j => ‖amp v j‖^2) = v := by
  funext j
  rw [amp,Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hv j)]

theorem frame_transfer (u : Fin M → ℂ) (A : Matrix (Fin s) (Fin s) ℂ)
    (h : Match (H+s-1) (fun j => ‖u j‖^2) v) (hv : ∀ j, 0 ≤ v j)
    (ho : (frame u (poly A))ᴴ * frame u (poly A) = 1) :
    (frame (amp v) (poly A))ᴴ * frame (amp v) (poly A) = 1 := by
  rw [← ho]
  ext i k
  rw [frame_entry,amp_sq hv,frame_entry,poly_match h A (by simp : |(0:ℤ)| ≤ H)]

end Mimics.Quad
