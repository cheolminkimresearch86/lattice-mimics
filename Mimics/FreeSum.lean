module

public import Mimics.FreeRow

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

variable {V : Matrix (Fin M) (Fin L) ℂ}

def massG (W : Fin t → Fin L → ℂ) := vol W / L.descFactorial t
def extra (V : Matrix (Fin M) (Fin L) ℂ) (v : Fin L → ℂ) (x : Fin t → Fin M) :=
  massG (pushRow (V ∘ x) v)

theorem massG_grid (hv : Vᴴ * V = 1) (x : Fin t → Fin M) :
    massG (V ∘ x) = ordered (FiniteLaw.weight V) x := by
  apply Complex.ofReal_injective
  rw [determinant hv, Fintype.card_fin,massG,Complex.ofReal_div,Complex.ofReal_natCast,vol_cast]
  rfl

theorem massG_perm (W : Fin t → Fin L → ℂ) (e : Fin t ≃ Fin t) :
    massG (W ∘ e) = massG W := by
  unfold massG vol
  rw [show blockG (W ∘ e) = (blockG W).submatrix e e from rfl,det_submatrix_equiv_self]

theorem extra_comm (W : Fin t → Fin L → ℂ) (u v : Fin L → ℂ) :
    massG (pushRow (pushRow W u) v) = massG (pushRow (pushRow W v) u) := by
  let e := Equiv.swap (Fin.last t).castSucc (Fin.last (t+1))
  have he : pushRow (pushRow W u) v = pushRow (pushRow W v) u ∘ e := by
    funext i
    cases i using Fin.lastCases
    · simp [e]
    next k =>
      cases k using Fin.lastCases
      · simp [e]
      next j =>
        have h : j.castSucc.castSucc ≠ (Fin.last t).castSucc := by simp
        simp [e, Equiv.swap_apply_of_ne_of_ne h (Fin.castSucc_ne_last _)]
  rw [he,massG_perm]

theorem massG_sum (hv : Vᴴ * V = 1) (ht : t < L) (W : Fin t → Fin L → ℂ) :
    ∑ i, massG (pushRow W (V i)) = massG W := by
  have h : (L:ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  simp only [massG,← sum_div, free_sum W hv,Nat.descFactorial_succ,Nat.cast_mul,
    Nat.cast_sub ht.le,mul_div_mul_left _ _ h]

theorem extra_bound (hv : Vᴴ * V = 1) (v : Fin L → ℂ) (x : Fin t → Fin M)
    (ht : t < L) :
    ((L:ℝ)-t)*extra V v x ≤ ordered (FiniteLaw.weight V) x * ∑ k, ‖v k‖^2 := by
  have h : (L:ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  rw [← massG_grid hv,extra,massG,massG,Nat.descFactorial_succ,Nat.cast_mul,
    Nat.cast_sub ht.le, ← mul_div_assoc,mul_div_mul_left _ _ h,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (free_bound _ _) (by positivity)

theorem snoc_sum {α : Type} [Fintype α] {R : Type*} [AddCommMonoid R]
    (f : (Fin (n+1) → α) → R) :
    ∑ x, f x = ∑ y : Fin n → α, ∑ i, f (Fin.snoc y i) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => α)) f,Fintype.sum_prod_type,sum_comm]; rfl

theorem extra_rows (hv : Vᴴ * V = 1) (v : Fin L → ℂ) (x : Fin t → Fin M)
    (hr : t+r < L) :
    ∑ y : Fin r → Fin M, extra V v (Fin.append x y) = extra V v x := by
  induction r with
  | zero =>
    have he (y : Fin 0 → Fin M) : Fin.append x y = x := Fin.append_right_nil x y rfl
    simp only [he, Fintype.sum_unique]
  | succ r ih =>
    rw [snoc_sum,← ih (by omega)]
    refine sum_congr rfl fun y _ => ?_
    have he (i : Fin M) : V ∘ (Fin.snoc (Fin.append x y) i : Fin (t+r+1) → Fin M) =
        pushRow (V ∘ (Fin.append x y)) (V i) :=
      Fin.comp_snoc (fun j => V j) _ _
    simp only [Fin.append_snoc,extra,he]
    change ∑ i, massG (pushRow (pushRow (V ∘ Fin.append x y) (V i)) v) = _
    simp_rw [extra_comm _ _ v]
    exact massG_sum hv (by omega) _

end Mimics.Quad
