module

public import Mimics.ProjectionTail
public import Mathlib.Data.Finset.Option

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Function
variable [Fintype ι] (p q : Weight ι) (r : ℕ)

def mixture (S : Finset (Option ι)) : ℝ :=
  if none ∈ S then p S.eraseNone else q S.eraseNone

omit [Fintype ι] in
theorem mixture_pos (hp : ∀ T, 0 ≤ p T) (hq : ∀ T, 0 ≤ q T)
    (S : Finset (Option ι)) : 0 ≤ mixture p q S := by
  unfold mixture
  split
  · exact hp _
  · exact hq _

theorem yes_transfer (f : Finset (Option ι) → ℝ) :
    (∑ T ∈ yes (layer (Option ι) (r+1)) none, f T) =
      ∑ S ∈ layer ι r, f (insertNone S) := by
  refine sum_bij' (fun T _ => T.eraseNone) (fun S _ => insertNone S) ?_ ?_ ?_ ?_ ?_
  · intro T h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    simp only [layer,mem_filter,mem_univ,true_and] at h1 ⊢
    rw [card_eraseNone_of_mem h2,h1,Nat.add_sub_cancel]
  · intro S h
    simp [layer,yes,(mem_filter.mp h).2]
  · intro T h
    rw [insertNone_eraseNone,insert_eq_of_mem (mem_filter.mp h).2]
  · intro S _
    exact eraseNone_insertNone S
  · intro T h
    rw [insertNone_eraseNone,insert_eq_of_mem (mem_filter.mp h).2]

theorem no_transfer (f : Finset (Option ι) → ℝ) :
    (∑ T ∈ no (layer (Option ι) (r+1)) none, f T) =
      ∑ S ∈ layer ι (r+1), f (S.map Embedding.some) := by
  refine sum_bij' (fun T _ => T.eraseNone) (fun S _ => S.map Embedding.some) ?_ ?_ ?_ ?_ ?_
  · intro T h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    simp only [layer,mem_filter,mem_univ,true_and] at h1 ⊢
    rw [card_eraseNone_of_notMem h2,h1]
  · intro S h
    simp [layer,no,(mem_filter.mp h).2]
  · intro T h
    rw [map_some_eraseNone,erase_eq_of_notMem (mem_filter.mp h).2]
  · intro S _
    exact eraseNone_map_some S
  · intro T h
    rw [map_some_eraseNone,erase_eq_of_notMem (mem_filter.mp h).2]

theorem yes_value (f : Weight ι) :
    val (mixture p q) (yes (layer (Option ι) (r+1)) none) (fun T => f T.eraseNone) =
      val p (layer ι r) f := by
  unfold val
  rw [yes_transfer]
  simp [mixture]

theorem no_value (f : Weight ι) :
    val (mixture p q) (no (layer (Option ι) (r+1)) none) (fun T => f T.eraseNone) =
      val q (layer ι (r+1)) f := by
  unfold val
  rw [no_transfer]
  simp [mixture]

theorem yes_weight : mass (mixture p q) (yes (layer (Option ι) (r+1)) none) =
    mass p (layer ι r) := by
  simpa [mass,val] using yes_value p q r (fun _ => 1)

theorem no_weight : mass (mixture p q) (no (layer (Option ι) (r+1)) none) =
    mass q (layer ι (r+1)) := by
  simpa [mass,val] using no_value p q r (fun _ => 1)

theorem incl_yes_switch (I : Finset ι) :
    mass (mixture p q) (incl (yes (layer (Option ι) (r+1)) none) (I.map Embedding.some)) =
      mass p (incl (layer ι r) I) := by
  unfold mass incl
  rw [sum_filter,yes_transfer]
  have he (T : Finset ι) : I.map Embedding.some ⊆ insertNone T ↔ I ⊆ T := by
    simp [Finset.subset_iff]
  simp [mixture,he, ← sum_filter]

theorem incl_no_switch (I : Finset ι) :
    mass (mixture p q) (incl (no (layer (Option ι) (r+1)) none) (I.map Embedding.some)) =
      mass q (incl (layer ι (r+1)) I) := by
  unfold mass incl
  rw [sum_filter,no_transfer]
  simp [mixture,← sum_filter]

end Mimics.Cover
