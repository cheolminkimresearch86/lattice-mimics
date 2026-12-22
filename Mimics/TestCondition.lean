module

public import Mimics.LinearTest

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Complex
variable {w : Weight ι} {s : Family ι} {j k : ι}

def scaled (z : ι → ℂ) (k : ι) (r : ℝ) (i : ι) :=
   (if i = k then (r:ℂ) else 1) * z i

omit [Fintype ι] in
theorem scaled_nonneg {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).im) {r : ℝ} (hr : 0 ≤ r) (k i : ι) :
    0 ≤ (scaled z k r i).im := by
  by_cases hi : i = k
  · simpa [scaled,hi] using mul_nonneg hr (hz k)
  · simpa [scaled,hi] using hz i

omit [Fintype ι] in
theorem scale_form (w : Weight ι) (s : Family ι) (h : k ≠ j) (z : ι → ℂ) (r : ℝ) :
    form w s j (scaled z k r) =
      form w (no s k) j z + (r:ℂ) * form w (yes s k) j z := by
  unfold form yes no
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  have hm : ∏ i ∈ T.erase j, (if i = k then (r:ℂ) else 1) =
      if k ∈ T.erase j then (r:ℂ) else 1 :=
    prod_ite_eq' _ k (fun _ => (r:ℂ))
  simp only [scaled,prod_mul_distrib,hm,mem_erase,h,ne_eq,not_false_eq_true,true_and]
  by_cases he : k ∈ T <;> simp [he]
  ring

omit [Fintype ι] in
theorem yes_no (s : Family ι) (j k : ι) : yes (no s j) k = no (yes s k) j := by
  ext; simp [yes,no,and_comm,and_left_comm]

omit [Fintype ι] in
theorem yes_yes (s : Family ι) (j k : ι) : yes (yes s j) k = yes (yes s k) j := by
  ext; simp [yes,and_comm,and_left_comm]

omit [Fintype ι] in
theorem no_no (s : Family ι) (j k : ι) : no (no s j) k = no (no s k) j := by
  ext; simp [no,and_comm,and_left_comm]

omit [Fintype ι] in
theorem regular_no (h : Regular w s) (k : ι) : Regular w (no s k) := by
  intro j z hz
  by_cases he : k = j
  · subst k
    have h0 : yes (no s j) j = ∅ := by ext; simp [no,yes]
    simp [h0,form,cross]
  have ht := h j _ (scaled_nonneg hz le_rfl k)
  rw [scale_form _ _ he,scale_form _ (yes s j) he,no_no s j k,← yes_no s k j] at ht
  simpa using ht

theorem cross_scale (r : ℝ) (A B : ℂ) : cross (r*A) (r*B) = r^2 * cross A B := by
  simp [cross]
  ring

theorem cross_at_infinity (A B C D : ℂ)
    (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ cross (A + r*B) (C + r*D)) :
    0 ≤ cross B D := by
  have ht (ε : ℝ) (he : 0 < ε) : 0 ≤ cross (ε*A+B) (ε*C+D) := by
    have hu := mul_nonneg (sq_nonneg ε) (h ε⁻¹ (by positivity))
    rw [← cross_scale,ofReal_inv,mul_add, mul_add (ε:ℂ) C, mul_inv_cancel_left₀
      (ofReal_ne_zero.mpr he.ne'),mul_inv_cancel_left₀ (ofReal_ne_zero.mpr he.ne')] at hu
    exact hu
  simpa using cross_limit (A := fun r => r*A+B) (B := fun r => r*C+D)
    (by fun_prop) (by fun_prop) ht

omit [Fintype ι] in
theorem regular_yes (h : Regular w s) (k : ι) : Regular w (yes s k) := by
  intro j z hz
  by_cases he : k = j
  · subst k
    have h0 : no (yes s j) j = ∅ := by ext; simp [no,yes]
    simp [h0,form,cross]
  refine cross_at_infinity (form w (no (no s j) k) j z) _
    (form w (no (yes s j) k) j z) _ ?_
  intro r hr
  have ht := h j _ (scaled_nonneg hz hr k)
  rw [scale_form _ _ he,scale_form _ (yes s j) he,yes_no s j k,yes_yes s j k] at ht
  exact ht

end Mimics.Stable
