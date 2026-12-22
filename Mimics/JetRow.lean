module

public import Mimics.PinLast

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

def fieldRow (M L : ℕ) (u : ℝ) (k : Fin L) :=
  harmonic L 1 u ^ k.val / (√(M:ℝ) : ℂ)
def jet (L : ℕ) (j : Fin M) (k : Fin L) :=
  (k.val:ℂ) * frequencyFactor L * fourier M L j k

theorem wave_at (hL : 0 < L) (j : Fin M) :
    harmonic L 1 (point M L j) = node j := by
  rw [point,harmonic_grid hL]
  simpa using mode_nat j 1

theorem mono_entry (j : Fin M) (k : Fin L) :
    fourier M L j k = node j ^ k.val / (√(M:ℝ) : ℂ) := by
  simp [Cycle.fourier, entry, node, wave_pow]

theorem jet_hasDeriv (hL : 0 < L) (j : Fin M) (k : Fin L) :
    HasDerivAt (fun u => fieldRow M L u k) (jet L j k) (point M L j) := by
  have h := ((first_deriv L (point M L j)).fun_pow k.val).div_const (√(M:ℝ) : ℂ)
  rw [wave_at hL] at h
  convert h using 1 <;> try rfl
  rw [jet,mono_entry]
  cases hk : k.val with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ];ring

theorem diff_last (W : Fin n → Fin (n+1) → ℂ)
    (f : ℝ → Fin (n+1) → ℂ) {u : ℝ} {d : Fin (n+1) → ℂ}
    (hf : ∀ i, HasDerivAt (fun x => f x i) (d i) u) :
    HasDerivAt (fun x => (Matrix.of (pushRow W (f x))).det)
      (Matrix.of (pushRow W d)).det u := by
  have h (v : Fin (n+1) → ℂ) : (Matrix.of (pushRow W v)).det =
      ∑ i, (-1 : ℂ)^(n+i.val) * v i * ((Matrix.of W).submatrix id i.succAbove).det := by
    rw [det_succ_row _ (Fin.last n)]
    refine sum_congr rfl fun i _ => ?_
    have he : (Matrix.of (pushRow W v)).submatrix (Fin.last n).succAbove i.succAbove =
        (Matrix.of W).submatrix id i.succAbove := by ext; simp
    rw [he, Matrix.of_apply,push_right,Fin.val_last]
  simp only [h]
  exact HasDerivAt.fun_sum fun i _ => ((hf i).const_mul _).mul_const _

theorem field_last (x : Fin n → Fin M) (u : ℝ) :
    (Matrix.of (pushRow (fourier M (n+1) ∘ x) (fieldRow M (n+1) u))).det =
      (↑(√(M:ℝ)) : ℂ)⁻¹^(n+1) * (altDet x * evalProd x (harmonic (n+1) 1 u)) := by
  have hm : Matrix.of (pushRow (fourier M (n+1) ∘ x) (fieldRow M (n+1) u)) =
      (↑(√(M:ℝ)) : ℂ)⁻¹ •
      vandermonde (Fin.snoc (node ∘ x) (harmonic (n+1) 1 u) : Fin (n+1) → ℂ) := by
    ext i k
    cases i using Fin.lastCases
    · simp [fieldRow,div_eq_mul_inv,mul_comm]
    · simp only [Matrix.of_apply,push_left,Matrix.smul_apply,vandermonde_apply,
        Fin.snoc_castSucc,Function.comp_apply,smul_eq_mul]
      change fourier M (n+1) _ k = _
      rw [mono_entry,div_eq_mul_inv,mul_comm]
  rw [hm,Matrix.det_smul,Fintype.card_fin,vander_last]

end Mimics.Quad
