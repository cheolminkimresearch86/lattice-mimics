module

public import Mimics.ConditionalMeans

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

def Osc (c : ι → ℝ) (f : Weight ι) : Prop :=
  ∀ t : Finset ι, ∀ j ∉ t, |f (insert j t) - f t| ≤ c j

variable {s : Family ι} {c : ι → ℝ} {w f : Weight ι} {i : ι} {r : ℕ}

theorem swap_oscillation (hf : Osc c f) {x y : Finset ι} (hx : i ∈ x)
    (hxy : x.erase i ⊆ y) (he : x.card = y.card)
    (hmax : ∀ j ∈ y, j ∉ x → c j ≤ c i) (hy : i ∉ y) :
    |f x - f y| ≤ 2*c i := by
  have ht := card_pos.mpr (show x.Nonempty from ⟨i,hx⟩)
  obtain ⟨j,hj,h⟩ := exists_eq_insert_iff.mpr
    (show x.erase i ⊆ y ∧ (x.erase i).card + 1 = y.card from
      ⟨hxy,by rw [card_erase_of_mem hx];omega⟩)
  have hjy : j ∈ y := h ▸ mem_insert_self _ _
  have hjx : j ∉ x := fun hj' => hj (mem_erase.mpr ⟨fun hc => hy (hc ▸ hjy),hj'⟩)
  have h1 := hf (x.erase i) i (notMem_erase _ _)
  have h2 := hf (x.erase i) j hj
  rw [insert_erase hx] at h1
  rw [h,abs_sub_comm] at h2
  refine (abs_sub_le _ (f (x.erase i)) _).trans ?_
  linarith [hmax j hjy hjx]

theorem conditional_range [Fintype ι] {ok : Family ι → Prop} (hw : ∀ t, 0 ≤ w t)
    (hc : ClosedPairs w ok) (hs : ok s) (hr : ∀ t ∈ s, t.card = r)
    (hv : Varies w s i) (hf : Osc c f)
    (hmax : ∀ j, Varies w s j → c j ≤ c i) :
    |avg w (yes s i) f - avg w (no s i) f| ≤ 2*c i := by
  refine swap_range hw hc hs hr hv ?_
  intro x hx y hy h1 h2 hxy
  obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
  obtain ⟨hys,hyi⟩ := mem_filter.mp hy
  exact swap_oscillation hf hxi hxy ((hr x hxs).trans (hr y hys).symm)
    (fun j hj h => hmax j (varies_of_atoms hw hys hxs h2 h1 hj h)) hyi

end Mimics.Cover
