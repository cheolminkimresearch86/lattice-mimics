module

public import Mimics.FederMihail

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

variable {s : Family ι} {f w : Weight ι} {i : ι} {r : ℕ}
def avg (w : Weight ι) (s : Family ι) (f : Weight ι) := val w s f / mass w s
def deduct (f : Weight ι) (i : ι) (d : ℝ) : Weight ι :=
  fun t => if i ∈ t then f t - d else f t

/-- Comparisons between equal-rank atoms only need one swap. -/
theorem deduct_rising (hr : ∀ t ∈ s, t.card = r) {d : ℝ}
    (h : ∀ x ∈ yes s i, ∀ y ∈ no s i, 0 < w x → 0 < w y →
      x.erase i ⊆ y → f x - f y ≤ d) : Rising w s (deduct f i d) i := by
  intro x hx y hy h1 h2 hs
  by_cases hxy : x ⊆ y
  · rw [eq_of_subset_of_card_le hxy (by rw [hr y hy,hr x hx])]
  have hi : i ∈ x := by
    by_contra h0
    rw [erase_eq_of_notMem h0] at hs
    exact hxy hs
  have hj : i ∉ y := fun he => hxy (by simpa [insert_erase hi] using insert_subset he hs)
  simp only [deduct,hi,hj,ite_true,ite_false]
  linarith [h _ (mem_filter.mpr ⟨hx,hi⟩) _ (mem_filter.mpr ⟨hy,hj⟩) h1 h2 hs]

theorem deduct_yes (w : Weight ι) (f : Weight ι) (s : Family ι) (i : ι) (d : ℝ) :
    val w (yes s i) (deduct f i d) = val w (yes s i) f - d * mass w (yes s i) := by
  unfold val mass
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  simp [deduct,(mem_filter.mp ht).2]
  ring

theorem deduct_no (w : Weight ι) (f : Weight ι) (s : Family ι) (i : ι) (d : ℝ) :
    val w (no s i) (deduct f i d) = val w (no s i) f := by
  refine sum_congr rfl fun t ht => ?_
  simp [deduct,(mem_filter.mp ht).2]

theorem compare_averages [Fintype ι] {ok : Family ι → Prop} (hw : ∀ t, 0 ≤ w t)
    (hc : ClosedPairs w ok) (hs : ok s) (hr : ∀ t ∈ s, t.card = r)
    (hv : Varies w s i) {d : ℝ}
    (h : ∀ x ∈ yes s i, ∀ y ∈ no s i, 0 < w x → 0 < w y →
      x.erase i ⊆ y → f x - f y ≤ d) :
    avg w (yes s i) f - avg w (no s i) f ≤ d := by
  have ht := feder_mihail hw hc hs hr (deduct_rising hr h)
  rw [D_cross,deduct_yes,deduct_no,sub_nonpos,← div_le_div_iff₀ hv.1 hv.2, sub_div,
    mul_div_cancel_right₀ _ hv.1.ne'] at ht
  unfold avg
  linarith

omit [DecidableEq ι] in
theorem avg_neg (w : Weight ι) (s : Family ι) (f : Weight ι) :
    avg w s (fun t => -f t) = -avg w s f := by
  simp [avg,val,Finset.sum_neg_distrib,neg_div]

theorem swap_range [Fintype ι] {ok : Family ι → Prop} (hw : ∀ t, 0 ≤ w t)
    (hc : ClosedPairs w ok) (hs : ok s) (hr : ∀ t ∈ s, t.card = r)
    (hv : Varies w s i) {d : ℝ}
    (h : ∀ x ∈ yes s i, ∀ y ∈ no s i, 0 < w x → 0 < w y →
      x.erase i ⊆ y → |f x - f y| ≤ d) :
    |avg w (yes s i) f - avg w (no s i) f| ≤ d := by
  rw [abs_le]
  constructor
  · have hn := compare_averages (f := fun t => -f t) hw hc hs hr hv (d := d)
      (fun x hx y hy h1 h2 he => by linarith [(abs_le.mp (h x hx y hy h1 h2 he)).1])
    rw [avg_neg,avg_neg] at hn
    linarith
  · exact compare_averages hw hc hs hr hv
      (fun x hx y hy h1 h2 he => (abs_le.mp (h x hx y hy h1 h2 he)).2)

end Mimics.Cover
