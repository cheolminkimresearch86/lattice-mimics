module

public import Mimics.Alternating12

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cert

def den (y m : ℕ) := y^(2*m+1) * (2*m+1).factorial

def term (w : ℕ → ℕ) (x m : ℕ) : ℤ :=
  (-1:ℤ)^m * ↑(w m * x^(2*m+1))

def num (w : ℕ → ℕ) (x y : ℕ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) (term w x 0) (fun j acc => acc * Int.ofNat (y^2 * (2*j+2) * (2*j+3)) + term w x (j+1))

theorem num_succ (w : ℕ → ℕ) (x y : ℕ) (j : ℕ) :
    num w x y (j+1) = num w x y j * Int.ofNat (y^2 * (2*j+2) * (2*j+3)) + term w x (j+1) := rfl

def trunc (w : ℕ → ℕ) (x : ℝ) (m : ℕ) :=
  alt (fun j => (w j : ℝ) * x^(2*j+1) / (2*j+1).factorial) (m+1)

theorem den_pos {y : ℕ} (hy : 0 < y) (m : ℕ) : 0 < den y m :=
  Nat.mul_pos (pow_pos hy _) (Nat.factorial_pos _)

theorem den_step (y j : ℕ) :
    den y (j+1) = den y j * (y^2 * (2*j+2) * (2*j+3)) := by
  unfold den
  rw [show 2*(j+1)+1=2*j+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*j+1),
    pow_succ,pow_succ _ (2*j+1)]
  ring

theorem term_exact (w : ℕ → ℕ) (x y m : ℕ) (hy : 0 < y) :
    (term w x m : ℝ) = (-1:ℝ)^m * ((w m : ℝ) * (x/(y:ℝ))^(2*m+1) /
    (2*m+1).factorial) * den y m := by
  have h : (0:ℝ) < (2*m+1).factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [term,den,div_pow]
  push_cast
  field_simp

theorem trunc_exact (w : ℕ → ℕ) (x y m : ℕ) (hy : 0 < y) :
    (num w x y m : ℝ) = trunc w (x/(y:ℝ)) m * den y m := by
  induction m with
  | zero =>
    rw [show num w x y 0 = term w x 0 from rfl,term_exact w x y 0 hy]
    simp [trunc,alt]
  | succ m ih =>
    rw [num_succ,Int.cast_add,Int.cast_mul,ih,term_exact w x y _ hy]
    unfold trunc
    rw [alt_step _ (m+1),add_mul]
    congr 1
    rw [den_step,Nat.cast_mul,Int.ofNat_eq_natCast,Int.cast_natCast,mul_assoc]

def oneW (_ : ℕ) := 1
def atanW (j : ℕ) := (2*j).factorial

theorem atan_error {x : ℝ} (h : x ∈ Set.Ico (0:ℝ) 1) :
    |Real.arctan x - trunc atanW x 41| ≤ x^85/85 := by
  let f := fun j : ℕ => x^(2*j+1) / (↑(2*j+1 : ℕ):ℝ)
  have h1 := h.1
  have hm : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one h1 h.2.le (by omega : 2*i+1 ≤ 2*j+1))
      (by positivity) (by norm_cast;omega)
  have hs : HasSum (fun j => (-1:ℝ)^j*f j) (Real.arctan x) := by
    simpa only [f,←mul_div_assoc] using Real.hasSum_arctan
      (show ‖x‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg h1];exact h.2)
  have he : (fun j => (atanW j : ℝ)*x^(2*j+1) / (2*j+1).factorial) = f := by
    funext j
    have ht : (0:ℝ) < (2*j).factorial := by exact_mod_cast Nat.factorial_pos _
    simp only [f,atanW,Nat.factorial_succ]
    push_cast
    field_simp
  unfold trunc
  rw [he]
  have H := even_error hm hs 21
  change |Real.arctan x - alt f 42| ≤ x^85 / (↑(85:ℕ):ℝ) at H
  exact_mod_cast H

theorem sine_error {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 2) :
    |Real.sin x - trunc oneW x 30| ≤ (2:ℝ)^63 / (63:ℕ).factorial := by
  let f := fun j : ℕ => x^(2*j+1) / (↑(2*j+1).factorial:ℝ)
  have h1 := h.1
  have hm : Antitone f := by
    refine antitone_nat_of_succ_le fun j => ?_
    dsimp [f]
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ (2*j+1),pow_succ,pow_succ _ (2*j+1)]
    have ht : (0:ℝ) < (2*j+1).factorial := by exact_mod_cast Nat.factorial_pos _
    push_cast
    field_simp
    have hu : x*x ≤ ((2:ℝ)*j+1+1+1)*(2*j+1+1) := by nlinarith [h.2]
    nlinarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg h1 (2*j+1))]
  have hs : HasSum (fun j => (-1:ℝ)^j*f j) (Real.sin x) := by
    simpa only [f,←mul_div_assoc] using Real.hasSum_sin x
  have H := odd_error hm hs 15
  have hh : f 31 ≤ (2:ℝ)^63/(63:ℕ).factorial :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 h.2 63) (by positivity)
  simpa only [trunc,oneW,Nat.cast_one,one_mul,f] using H.trans hh

end Mimics.Cert
