module

public import Mimics.CovarianceStep

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

variable {s : Family ι} {f w : Weight ι} {i : ι}

/-- A function monotone on the coordinates other than i, on positive atoms only. -/
def Rising (w : Weight ι) (s : Family ι) (f : Weight ι) (i : ι) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, 0 < w x → 0 < w y → x.erase i ⊆ y → f x ≤ f y

theorem witnesses (hw : ∀ t, 0 ≤ w t) (h : 0 < D w s f i) :
    ∃ x ∈ yes s i, ∃ y ∈ no s i, 0 < w x ∧ 0 < w y ∧ f y < f x := by
  rw [D_cross,sub_pos] at h
  by_contra! bad
  apply h.not_ge
  rw [mul_comm (val w (no s i) f)]
  unfold val mass
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro x hx
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro y hy
  rcases (hw x).eq_or_lt with h0|h0
  · simp [← h0]
  rcases (hw y).eq_or_lt with h1|h1
  · simp [← h1]
  have hb := mul_le_mul_of_nonneg_left (bad x hx y hy h0 h1) (mul_nonneg (hw x) (hw y))
  linarith

def Varies (w : Weight ι) (s : Family ι) (i : ι) : Prop :=
  0 < mass w (yes s i) ∧ 0 < mass w (no s i)

theorem varies_of_atoms (hw : ∀ t, 0 ≤ w t) {x y : Finset ι} (hx : x ∈ s) (hy : y ∈ s)
    (h1 : 0 < w x) (h2 : 0 < w y) (hi : i ∈ x) (ho : i ∉ y) : Varies w s i := by
  constructor
  · exact h1.trans_le (single_le_sum (f := w) (fun t _ => hw t)
      (show x ∈ yes s i from mem_filter.mpr ⟨hx,hi⟩))
  · exact h2.trans_le (single_le_sum (f := w) (fun t _ => hw t)
      (show y ∈ no s i from mem_filter.mpr ⟨hy,ho⟩))

theorem two_others {r : ℕ} (hw : ∀ t, 0 ≤ w t) (hr : ∀ t ∈ s, t.card = r)
    (hf : Rising w s f i) (h : 0 < D w s f i) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Varies w s j ∧ Varies w s k := by
  obtain ⟨x,hx,y,hy,h1,h2,hl⟩ := witnesses hw h
  obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
  obtain ⟨hys,hyi⟩ := mem_filter.mp hy
  have hb : ¬ x.erase i ⊆ y := fun hsub => hl.not_ge (hf x hxs y hys h1 h2 hsub)
  obtain ⟨j,hjx,hjy⟩ := not_subset.mp hb
  obtain ⟨hji,hxj⟩ := mem_erase.mp hjx
  have hn : ¬ y ⊆ x := by
    intro hs
    have he := eq_of_subset_of_card_le hs (by rw [hr x hxs,hr y hys])
    exact hyi (he.symm ▸ hxi)
  obtain ⟨k,hky,hkx⟩ := not_subset.mp hn
  exact ⟨j,k,Ne.symm hji,fun e => hkx (e ▸ hxi),fun e => hkx (e ▸ hxj),
    varies_of_atoms hw hxs hys h1 h2 hxj hjy,varies_of_atoms hw hys hxs h2 h1 hky hkx⟩

theorem varying_split {j : ι} (h : Varies w s j) :
    (yes s j).card < s.card ∧ (no s j).card < s.card := by
  obtain ⟨x,hx⟩ := nonempty_of_ne_empty (show yes s j ≠ ∅ from fun he => by
    have := h.1
    simp [mass,he] at this)
  obtain ⟨y,hy⟩ := nonempty_of_ne_empty (show no s j ≠ ∅ from fun he => by
    have := h.2
    simp [mass,he] at this)
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  obtain ⟨hy,hyi⟩ := mem_filter.mp hy
  exact ⟨card_lt_card ⟨filter_subset _ _,fun he => hyi (mem_filter.mp (he hy)).2⟩,
    card_lt_card ⟨filter_subset _ _,fun he => (mem_filter.mp (he hx)).2 hxi⟩⟩

end Mimics.Cover
