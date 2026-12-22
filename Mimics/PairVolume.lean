module

public import Mimics.JetProduct

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

def crossV (v w : Fin L → ℂ) := ∑ k, v k * conj (w k)

theorem self_cross (v : Fin L → ℂ) :
    crossV v v = ((∑ k, ‖v k‖^2:ℝ):ℂ) := by
  simp only [crossV,Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem cross_flip (v w : Fin L → ℂ) : crossV w v = conj (crossV v w) := by
  simp [crossV,map_sum,mul_comm]

theorem pair_vol (V : Matrix (Fin M) (Fin L) ℂ) (v : Fin L → ℂ) (j : Fin M) :
    (extra V v (fun _ : Fin 1 => j):ℂ) =
    (crossV (V j) (V j) * crossV v v - crossV (V j) v * crossV v (V j)) /
      (L.descFactorial 2:ℂ) := by
  rw [extra,massG,Complex.ofReal_div,vol_cast,Complex.ofReal_natCast,blockG,det_fin_two]
  let W := pushRow (V ∘ (fun _ : Fin 1 => j)) v
  have h0 : W 0 = V j := push_left _ _ 0
  have h1 : W 1 = v := push_right _ _
  change (crossV (W 0) (W 0) * crossV (W 1) (W 1) -
    crossV (W 0) (W 1) * crossV (W 1) (W 0)) / _ = _
  rw [h0,h1]

theorem row_mod (j : Fin M) (k : Fin L) :
    fourier M L j k * conj (fourier M L j k) = 1/(M:ℂ) := by
  change entry M j.val k.val * star (entry M j.val k.val) = _
  rw [entry_product,sub_self]
  simp [angle,wave]

theorem row_cross (j : Fin M) (L : ℕ) :
    crossV (fourier M L j) (fourier M L j) = (L:ℂ)/M := by
  rw [crossV]
  simp only [row_mod,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem sum_one (L : ℕ) : ∑ k : Fin L, (k.val:ℂ) = L*(L-1:ℂ)/2 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,ih,Fin.val_last,Nat.cast_succ]
    ring

theorem sum_two (L : ℕ) : ∑ k : Fin L, (k.val:ℂ)^2 = L*(L-1:ℂ)*(2*L-1)/6 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,ih,Fin.val_last,Nat.cast_succ]
    ring

theorem jet_cross (j : Fin M) (L : ℕ) :
    crossV (jet L j) (fourier M L j) = (L*(L-1:ℂ)/2) * frequencyFactor L / M := by
  rw [crossV]
  simp only [jet, mul_assoc, row_mod,←sum_mul,sum_one]
  ring

theorem jet_self (j : Fin M) (L : ℕ) :
    crossV (jet L j) (jet L j) =
      (L*(L-1:ℂ)*(2*L-1)/6) * ((↑(2*π/L:ℝ):ℂ)^2) / M := by
  have h (k : Fin L) : jet L j k * conj (jet L j k) =
      (k.val:ℂ)^2 * ((↑(2*π/L:ℝ):ℂ)^2) / M := by
    rw [jet, map_mul,map_mul,map_natCast, mul_mul_mul_comm, row_mod,
      frequencyFactor,map_mul, Complex.conj_I,Complex.conj_ofReal]
    linear_combination -((k.val:ℂ)^2*(↑(2*π/L:ℝ):ℂ)^2/M) * Complex.I_sq
  rw [crossV]
  simp only [h,←sum_div,←sum_mul,sum_two]

end Mimics.Quad
