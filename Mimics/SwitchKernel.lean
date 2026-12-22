module

public import Mimics.Switch

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate

open Function

def expand (K : Matrix ι ι ℂ) (v : ι → ℂ) : Matrix ι ι ℂ :=
  .of fun i j => K i j + v i * conj (v j)

def auxiliary (K : Matrix ι ι ℂ) (v : ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  .of fun i j =>
    match i,j with
    | none,none => 1/2
    | some a,none => v a / 2
    | none,some b => conj (v b) / 2
    | some a,some b => K a b + v a * conj (v b) / 2

variable (K : Matrix ι ι ℂ) (v : ι → ℂ)

omit [DecidableEq ι] in
theorem auxiliary_herm (hk : K.IsHermitian) : (auxiliary K v).IsHermitian := by
  have ht (i j) : conj (K i j) = K j i := hk.apply j i
  ext (i|i) (j|j) <;> simp [auxiliary,ht]
  ring

omit [DecidableEq ι] in
theorem on_pivot (i j : ι) :
    pivot (auxiliary K v) none (1/2) (some i) (some j) = K i j := by
  simp [auxiliary,pivot]
  ring

omit [DecidableEq ι] in
theorem off_pivot (i j : ι) :
    pivot (auxiliary K v) none (1/2-1) (some i) (some j) = expand K v i j := by
  simp [auxiliary,pivot,expand]
  norm_num
  ring

theorem restrict_minor (H : Matrix (Option ι) (Option ι) ℂ)
    (he : ∀ i j, H (some i) (some j) = K i j) (I : Finset ι) :
    minor H (I.map Embedding.some) = minor K I := by
  rw [minor, ← det_submatrix_equiv_self (equivMap Embedding.some I)]
  unfold minor
  congr 1
  ext i j
  exact he _ _

theorem minor_on (I : Finset ι) :
    minor (auxiliary K v) (insertNone I) = (1/2) * minor K I := by
  have h : insertNone I = insert none (I.map Embedding.some) := by
    ext (x|x) <;> simp
  rw [h,insert_det _ _ _ (by simp)]
  change (border _ _ _ (1/2)).det = _
  rw [border_schur _ _ _ (by norm_num), restrict_minor K _ (on_pivot K v)]

theorem minor_off (I : Finset ι) :
    2 * minor (auxiliary K v) (I.map Embedding.some) = minor K I + minor (expand K v) I := by
  have ht := border_sub (auxiliary K v) none (I.map Embedding.some) (1/2)
  rw [border_schur _ _ _ (by norm_num),border_schur _ _ _ (by norm_num),
    restrict_minor K _ (on_pivot K v),restrict_minor (expand K v) _ (off_pivot K v)] at ht
  linear_combination 2 * ht

end Mimics.Cover
