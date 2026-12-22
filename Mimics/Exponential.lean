module

public import Mimics.Exposure

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Real
variable [Fintype ι] {s : Family ι} {w f : Weight ι} {c : ι → ℝ} {ok : Family ι → Prop}

structure RangeTree (w : Weight ι) (ok : Family ι → Prop) (c : ι → ℝ) (f : Weight ι) : Prop where
  inside : ∀ s, ok s → ∀ i, ok (yes s i)
  outside : ∀ s, ok s → ∀ i, ok (no s i)
  step : ∀ s, ok s → (∃ j, Varies w s j) →
    ∃ i, Varies w s i ∧ |avg w (yes s i) f - avg w (no s i) f| ≤ 2*c i

theorem fixed_tree (hw : ∀ t, 0 ≤ w t) (hp : ClosedPairs w ok) (hf : Osc c f) (r : ℕ) :
    RangeTree w (fun t => ok t ∧ ∀ x ∈ t, x.card = r) c f := by
  classical
  refine ⟨fun t h i => ⟨hp.inside t h.1 i,fun x hx => h.2 x (mem_filter.mp hx).1⟩,
    fun t h i => ⟨hp.outside t h.1 i,fun x hx => h.2 x (mem_filter.mp hx).1⟩,?_⟩
  rintro t ⟨ht,hr⟩ ⟨j,hj⟩
  let u := univ.filter (Varies w t)
  obtain ⟨i,hi,hm⟩ := exists_max_image u c ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hv := (mem_filter.mp hi).2
  exact ⟨i,hv,conditional_range hw hp ht hr hv hf
    (fun k hk => hm _ (mem_filter.mpr ⟨mem_univ k,hk⟩))⟩

omit [Fintype ι] in
theorem tree_exp (hw : ∀ t, 0 ≤ w t) (h : RangeTree w ok c f) (hs : ok s)
    (hm : 0 < mass w s) (u : ℝ) (T : Finset ι) (ht : ∀ j, Varies w s j → j ∈ T) :
    expVal w s f u ≤ mass w s * exp (u * avg w s f + u^2 * (∑ j ∈ T, c j ^ 2) / 2) := by
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    by_cases hv : ∃ j, Varies w s j
    · obtain ⟨i,hi,hr⟩ := h.step s hs hv
      have he := sum_erase_add T (fun j => c j ^ 2) (ht i hi)
      rw [← he]
      obtain ⟨hy,hn⟩ := varying_split hi
      have sub1 : yes s i ⊆ s := filter_subset _ _
      have sub0 : no s i ⊆ s := filter_subset _ _
      refine merge hi hr
        (ih _ ⟨sub1,fun h' => hy.not_ge (card_le_card h')⟩ (h.inside s hs i)
          hi.1 (T.erase i) ?_)
        (ih _ ⟨sub0,fun h' => hn.not_ge (card_le_card h')⟩ (h.outside s hs i)
          hi.2 (T.erase i) ?_)
      · intro j hj
        exact mem_erase.mpr ⟨fun e => yes_fixed s i w (e ▸ hj),
          ht j (varies_mono hw sub1 hj)⟩
      · intro j hj
        exact mem_erase.mpr ⟨fun e => no_fixed s i w (e ▸ hj),
          ht j (varies_mono hw sub0 hj)⟩
    · rw [expVal, avg_of_const (a := exp (u*avg w s f)) hw (fun x hx h1 => by
        rw [no_variation hm hw hv f _ hx h1])]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_add_of_nonneg_right ?_)) hm.le
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)

theorem fixed_mgf {r : ℕ} (hw : ∀ t, 0 ≤ w t) (hp : ClosedPairs w ok)
    (hs : ok s) (hr : ∀ t ∈ s, t.card = r) (hm : 0 < mass w s) (hf : Osc c f) (u : ℝ) :
    expVal w s f u ≤ mass w s * exp (u*avg w s f + u^2*(∑ j,c j^2)/2) :=
  tree_exp hw (fixed_tree hw hp hf r) ⟨hs,hr⟩ hm u univ (fun _ _ => mem_univ _)

end Mimics.Cover
