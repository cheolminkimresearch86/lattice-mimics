module

public import Mimics.LocalShell

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


variable {T Y : Finset (Fin M)} {Λ w : Fin M → ℝ} {C c : ℝ}

def bump (γ : ℝ) (T : Finset (Fin M)) (Λ : Fin M → ℝ) (y j : Fin M) :=
  (Λ y / perturb T y) * (perturb T j * loc γ y j)

def changeAt (γ : ℝ) (T Y : Finset (Fin M)) (Λ : Fin M → ℝ) (j : Fin M) :=
  ∑ y ∈ Y, bump γ T Λ y j

def cost (C c γ : ℝ) := 4*c*exp (ceilingCost C γ)
def amount (C c γ : ℝ) := 1 / (2*(1+4*cost C c γ))

theorem amount_pos (C : ℝ) (hc : 0 < c) (γ : ℝ) : 0 < amount C c γ := by
  unfold amount cost
  positivity

theorem change_null (he : M%2=0) (Λ : Fin M → ℝ)
    (h : Y.Nonempty → 2*(D + modesUsed γ M (cutoff γ M)) < M - oddCount T) :
    Null D (changeAt γ T Y Λ) := by
  intro b hb
  unfold sums changeAt bump
  simp only [Complex.ofReal_sum,sum_mul,Complex.ofReal_mul]
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  have hw := localized_null he T y (h ⟨y,hy⟩) b hb
  simp only [sums,Complex.ofReal_mul,mul_assoc] at hw
  simp only [loc,mul_assoc]
  rw [← mul_sum,hw,mul_zero]

theorem bump_nn (he : M%2=0) (hy : Y ⊆ T) (hΛ : ∀ y ∈ Y, 0 ≤ Λ y)
    {y j : Fin M} (h : y ∈ Y) (hj : j ∈ T) :
    0 ≤ bump γ T Λ y j :=
  mul_nonneg (div_nonneg (hΛ _ h) (perturb_pos he (hy h)).le)
    (mul_nonneg (perturb_pos he hj).le (window_nn ..))

theorem change_self (he : M%2=0) (hy : Y ⊆ T) (hΛ : ∀ y ∈ Y, 0 ≤ Λ y)
    {j : Fin M} (hj : j ∈ Y) : Λ j ≤ changeAt γ T Y Λ j := by
  have ee : bump γ T Λ j j = Λ j := by
    rw [bump,loc,window_diag,mul_one,div_mul_cancel₀ _ (perturb_pos he (hy hj)).ne']
  exact ee.ge.trans (single_le_sum (f:=fun y => bump γ T Λ y j)
    (fun _ h => bump_nn he hy hΛ h (hy hj)) hj)

structure Distort (T Y : Finset (Fin M)) (w Λ : Fin M → ℝ) (C c : ℝ) : Prop where
  root : ∀ y ∈ Y, ∀ j ∉ T, |perturb T j / perturb T y| ≤ exp (C * psi (sep j y))
  site : ∀ y ∈ Y, ∀ j ∉ T, Λ y ≤ c*w j * exp (C * psi (sep j y))

theorem bump_bound (hg : 0 < γ) (hC : 0 ≤ C) (hc : 0 < c)
    (hw : OnComplement T w) (hy : Y ⊆ T) (hΛ : ∀ y ∈ Y, 0 ≤ Λ y)
    (hd : Distort T Y w Λ C c) {y j : Fin M} (h : y ∈ Y) (hj : j ∉ T) :
    |bump γ T Λ y j| ≤ cost C c γ * w j / (sep j y:ℝ)^2 := by
  have hn : j ≠ y := fun e => hj (e ▸ hy h)
  have hp := hw.2 j hj
  have h0 : 0 ≤ loc γ y j := window_nn ..
  have he : bump γ T Λ y j = Λ y * (perturb T j / perturb T y) * loc γ y j := by
    unfold bump; ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (hΛ y h),abs_of_nonneg h0]
  calc
    _ ≤ c*w j*exp (C*psi (sep j y)) * exp (C*psi (sep j y)) *
        (4 * exp (-speed γ * (sep j y:ℝ)^(4/5:ℝ))) :=
      mul_le_mul (mul_le_mul (hd.site _ h _ hj) (hd.root _ h _ hj) (abs_nonneg _) (by positivity))
        (loc_decay hg hn) h0 (by positivity)
    _ = 4*c*w j*exp (2*C*psi (sep j y) - speed γ * (sep j y:ℝ)^(4/5:ℝ)) := by
      rw [show 2*C*psi (sep j y) - speed γ * (sep j y:ℝ)^(4/5:ℝ) =
        C*psi (sep j y) + C*psi (sep j y) + -speed γ * (sep j y:ℝ)^(4/5:ℝ) by ring,
        exp_add,exp_add]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (decays hC hg (sep_pos hn))
        (by positivity : 0 ≤ 4*c*w j)).trans
      unfold cost
      exact le_of_eq (by ring)

end Mimics.Quad
