module

public import Mimics.CovarianceWitness

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

variable [Fintype ι] {w : Weight ι} {s : Family ι} {f : Weight ι} {i : ι}

/-- The family predicate records exactly the allowed exposures. -/
structure ClosedPairs (w : Weight ι) (ok : Family ι → Prop) : Prop where
  inside : ∀ u, ok u → ∀ j, ok (yes u j)
  outside : ∀ u, ok u → ∀ j, ok (no u j)
  pair : ∀ u, ok u → ∀ i j, i ≠ j → Pair w u i j

omit [Fintype ι] in
theorem rising_mono {t : Family ι} (hf : Rising w s f i) (ht : t ⊆ s) :
    Rising w t f i :=
  fun x hx y hy => hf x (ht hx) y (ht hy)

/-- Homogeneity and the pair inequalities after every binary exposure suffice.
The observable can be real-valued. Supports need not have full mass on a layer. -/
theorem feder_mihail {r : ℕ} {ok : Family ι → Prop} (hw : ∀ t, 0 ≤ w t)
    (hc : ClosedPairs w ok) (hs : ok s) (hr : ∀ t ∈ s, t.card = r)
    (hf : Rising w s f i) : D w s f i ≤ 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_contra! hi
    have step (j : ι) (hj : i ≠ j) (hv : Varies w s j) :
        D w s f j ≤ -D w s f i := by
      have hy : yes s j ⊆ s := filter_subset _ _
      have hn : no s j ⊆ s := filter_subset _ _
      obtain ⟨h1,h0⟩ := varying_split hv
      exact j_step hw (hc.pair s hs i j hj) hv.1 hv.2
        (ih _ ⟨hy, fun h => h1.not_ge (card_le_card h)⟩
          (hc.inside _ hs j) (fun _ ht => hr _ (hy ht)) (rising_mono hf hy))
        (ih _ ⟨hn, fun h => h0.not_ge (card_le_card h)⟩
          (hc.outside _ hs j) (fun _ ht => hr _ (hn ht)) (rising_mono hf hn)) hi
    obtain ⟨j,k,hij,hik,hjk,hj,hk⟩ := two_others hw hr hf hi
    refine D_two hij hik hjk (sum_D hr) hi ?_ (step _ hij hj) (step _ hik hk)
    intro t ht
    by_cases hv : Varies w s t
    · exact (step _ ht.symm hv).trans (neg_nonpos.mpr hi.le)
    · have hn : mass w (yes s t) = 0 ∨ mass w (no s t) = 0 := by
        by_contra! h
        exact hv ⟨lt_of_le_of_ne (mass_nonneg _ _ hw) h.1.symm,
          lt_of_le_of_ne (mass_nonneg _ _ hw) h.2.symm⟩
      exact (not_varying hn hw).le

end Mimics.Cover
