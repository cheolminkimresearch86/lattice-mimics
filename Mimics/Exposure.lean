module

public import Mimics.Ranges
public import Mimics.BinaryHoeffding

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Real
variable {s t : Family ι} {w f : Weight ι} {i : ι} {c : ι → ℝ}

def expVal (w : Weight ι) (s : Family ι) (f : Weight ι) (u : ℝ) :=
  val w s (fun x => exp (u*f x))

theorem varies_mono (hw : ∀ t, 0 ≤ w t) (h : t ⊆ s) (hv : Varies w t i) :
    Varies w s i :=
  ⟨hv.1.trans_le (mass_mono _ hw (filter_subset_filter _ h)),
    hv.2.trans_le (mass_mono _ hw (filter_subset_filter _ h))⟩

theorem yes_fixed (s : Family ι) (i : ι) (w : Weight ι) : ¬ Varies w (yes s i) i := by
  intro h
  have he : no (yes s i) i = ∅ := by ext; simp [no,yes]
  have := h.2
  rw [he] at this
  simp [mass] at this

theorem no_fixed (s : Family ι) (i : ι) (w : Weight ι) : ¬ Varies w (no s i) i := by
  intro h
  have he : yes (no s i) i = ∅ := by ext; simp [no,yes]
  have := h.1
  rw [he] at this
  simp [mass] at this

omit [DecidableEq ι] in
theorem avg_of_const (hw : ∀ t, 0 ≤ w t) {a : ℝ}
    (h : ∀ x ∈ s, 0 < w x → f x = a) : val w s f = mass w s * a := by
  unfold val mass
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rcases (hw x).eq_or_lt with h0|h0
  · rw [← h0,zero_mul,zero_mul]
  · rw [h x hx h0]

theorem no_variation (hm : 0 < mass w s) (hw : ∀ t, 0 ≤ w t)
    (hv : ¬ ∃ j, Varies w s j) (f : Weight ι) :
    ∀ x ∈ s, 0 < w x → f x = avg w s f := by
  intro x hx h1
  have he : ∀ y ∈ s, 0 < w y → f y = f x := by
    intro y hy h2
    congr 1
    ext j
    constructor
    · intro h
      by_contra h'
      exact hv ⟨j,varies_of_atoms hw hy hx h2 h1 h h'⟩
    · intro h
      by_contra h'
      exact hv ⟨j,varies_of_atoms hw hx hy h1 h2 h h'⟩
  rw [avg,avg_of_const hw he,mul_div_cancel_left₀ _ hm.ne']

theorem mean_split (hv : Varies w s i) (f : Weight ι) :
    (mass w (yes s i)*avg w (yes s i) f + mass w (no s i)*avg w (no s i) f) /
      (mass w (yes s i)+mass w (no s i)) = avg w s f := by
  unfold avg
  rw [mul_div_cancel₀ _ hv.1.ne', mul_div_cancel₀ _ hv.2.ne', ← split_val, ← split_mass]

theorem merge {u d v : ℝ} (hv : Varies w s i)
    (hr : |avg w (yes s i) f - avg w (no s i) f| ≤ 2*d)
    (h1 : expVal w (yes s i) f u ≤ mass w (yes s i) *
      exp (u*avg w (yes s i) f + u^2*v/2))
    (h0 : expVal w (no s i) f u ≤ mass w (no s i) *
      exp (u*avg w (no s i) f + u^2*v/2)) :
    expVal w s f u ≤ mass w s * exp (u*avg w s f + u^2*(v+d^2)/2) := by
  have hb := binary_mgf hv.1 hv.2 hr u
  rw [mean_split hv, ← split_mass] at hb
  have ht := mul_le_mul_of_nonneg_right hb (exp_pos (u^2*v/2)).le
  rw [expVal,split_val w s _ i]
  refine (add_le_add h1 h0).trans ?_
  rw [add_mul, mul_assoc, mul_assoc, mul_assoc, ← exp_add, ← exp_add, ← exp_add] at ht
  convert ht using 3
  ring

end Mimics.Cover
