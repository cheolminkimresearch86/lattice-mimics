module

public import Mimics.TestCondition

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Complex
variable {w : Weight ι} {s : Family ι} {j k : ι}
def probe (k i : ι) : ℂ := if i = k then 1 + I else 1

omit [Fintype ι] in
theorem probe_nonneg (k i : ι) : 0 ≤ (probe k i).im := by
  unfold probe
  split <;> simp

omit [Fintype ι] in
theorem probe_form (w : Weight ι) (s : Family ι) (h : k ≠ j) :
    form w s j (probe k) = (mass w s : ℂ) + (mass w (yes s k) : ℂ) * I := by
  unfold form mass yes
  rw [sum_filter,ofReal_sum,ofReal_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have he : ∏ i ∈ T.erase j, probe k i =
      if k ∈ T.erase j then 1 + I else 1 :=
    prod_ite_eq' _ k (fun _ => (1:ℂ) + I)
  rw [he]
  by_cases hi : k ∈ T <;> simp [hi,h,mul_add]

omit [Fintype ι] in
theorem regular_pair (hs : Regular w s) (h : k ≠ j) : Pair w s k j := by
  have ht := hs j _ (probe_nonneg k)
  rw [probe_form _ _ h,probe_form _ _ h] at ht
  simp [cross] at ht
  unfold Pair
  linarith

omit [Fintype ι] in
theorem regular_pairs (w : Weight ι) : ClosedPairs w (Regular w) :=
  ⟨fun _ => regular_yes,fun _ => regular_no,fun _ hs _ _ h => regular_pair hs h⟩

theorem on_layer {t : ℕ} (hw : Fixed w t) (T : Finset ι) (h : T ∉ layer ι t) :
    w T = 0 := by
  by_contra hn
  exact h (by simp [layer,hw.rank _ hn])

theorem regular_layer {t : ℕ} (hw : Fixed w t) (hu : Upper w) :
    Regular w (layer ι t) := by
  intro j z hz
  have he (p : Finset ι → Prop) [DecidablePred p] :
      form w ((layer ι t).filter p) j z = form w (univ.filter p) j z := by
    apply sum_subset (filter_subset_filter _ (subset_univ _))
    intro T hT hn
    have hm : T ∉ layer ι t := fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hT).2⟩)
    simp [on_layer hw T hm]
  unfold no yes
  rw [he,he]
  exact upper_regular hu j z hz

theorem subsample_pairs {L t : ℕ} (hw : Fixed w L) (ht : t ≤ L) (hu : Upper w) :
    Regular (subsample w t) (layer ι t) :=
  regular_layer (fixed_subsample hw ht) (upper_subsample hw ht hu)

end Mimics.Stable
