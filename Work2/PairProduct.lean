module

public import Work2.Model
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! Products in separate coordinates preserve Schwartz decay, including after the
linear change to an anchor and a displacement. No Fourier restriction is needed here. -/
noncomputable section
open SchwartzMap
open scoped ContDiff

namespace Work2.Model
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem deriv_projection {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : D →L[ℝ] G) (hl : ‖L‖ ≤ 1) (f : SchwartzMap G ℂ) (x : D) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i (⇑f) (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth _) x (n := i) le_rfl]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)

private theorem product_term (w : SchwartzMap E ℂ) (f : SchwartzMap F ℂ)
    (k i l : ℕ) (x : E × F) :
    ‖x‖ ^ k * (‖iteratedFDeriv ℝ i (⇑w) x.1‖ * ‖iteratedFDeriv ℝ l (⇑f) x.2‖) ≤
      max (SchwartzMap.seminorm ℝ k i w * SchwartzMap.seminorm ℝ 0 l f) (SchwartzMap.seminorm ℝ 0 i w * SchwartzMap.seminorm ℝ k l f) := by
  change max ‖x.1‖ ‖x.2‖ ^ k * _ ≤ _
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    apply le_trans _ (le_max_right _ _)
    rw [mul_left_comm]
    exact mul_le_mul (by simpa using le_seminorm ℝ 0 i w x.1)
      (le_seminorm ℝ k l f x.2) (by positivity) (apply_nonneg _ _)
  · rw [max_eq_left h, ← mul_assoc]
    apply le_trans _ (le_max_left _ _)
    exact mul_le_mul (le_seminorm ℝ k i w x.1) (by simpa using le_seminorm ℝ 0 l f x.2)
      (by positivity) (apply_nonneg _ _)

/-- External product of complex Schwartz maps on real normed spaces. -/
def externalProduct (w : SchwartzMap E ℂ) (f : SchwartzMap F ℂ) :
    SchwartzMap (E × F) ℂ where
  toFun x := w x.1 * f x.2
  smooth' := (w.smooth'.comp contDiff_fst).mul (f.smooth'.comp contDiff_snd)
  decay' k n := by
    let L := ContinuousLinearMap.fst ℝ E F
    let R := ContinuousLinearMap.snd ℝ E F
    let B := ContinuousLinearMap.mul ℝ ℂ
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by simpa [L] using norm_fst_le x
    have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun x => by simpa [R] using norm_snd_le x
    let M i := max (SchwartzMap.seminorm ℝ k i w * SchwartzMap.seminorm ℝ 0 (n-i) f)
      (SchwartzMap.seminorm ℝ 0 i w * SchwartzMap.seminorm ℝ k (n-i) f)
    refine ⟨‖B‖ * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * M i, ?_⟩
    intro x
    have hh := B.norm_iteratedFDeriv_le_of_bilinear (w.smooth'.comp L.contDiff)
      (f.smooth'.comp R.contDiff) x (n:=n) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [mul_left_comm, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_assoc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (deriv_projection L hL w x i) (deriv_projection R hR f x (n-i))
        (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans ?_
    exact product_term w f k i (n-i) x

@[simp] theorem externalProduct_apply (w : SchwartzMap E ℂ) (f : SchwartzMap F ℂ) (x : E × F) :
    externalProduct w f x = w x.1 * f x.2 := rfl

def anchorShear : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun x => (x.1, x.2-x.1)
    invFun := fun y => (y.1, y.2+y.1)
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_add' := fun x y => by ext <;> simp <;> ring
    map_smul' := fun a x => by ext <;> simp <;> ring
    continuous_toFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
    continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_fst) }

def anchoredPair (w f : SchwartzMap ℝ ℂ) : SchwartzMap (Coordinates 2) ℂ :=
  compCLMOfContinuousLinearEquiv ℂ ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans anchorShear)
    (externalProduct w f)

@[simp] theorem anchoredPair_apply (w f : SchwartzMap ℝ ℂ) (x : Coordinates 2) :
    anchoredPair w f x = w (x 0) * f (x 1 - x 0) := rfl

end Work2.Model
