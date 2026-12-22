module

public import Mimics.WindowError

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}

variable {a θ B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}

def patterns (A : Finset (Finset ℤ)) := ⋃ S ∈ A, ({S.val} : Set (Multiset ℤ))

theorem mem_patterns {Y : Multiset ℤ} :
    Y ∈ patterns A ↔ ∃ S ∈ A, Y = S.val := by simp [patterns]

theorem patterns_mass (R : Measure (Multiset ℤ)) [IsProbabilityMeasure R] (A : Finset (Finset ℤ)) :
    R.real (patterns A) = ∑ S ∈ A, R.real {S.val} := by
  have hd : (A : Set (Finset ℤ)).PairwiseDisjoint (fun S => ({S.val} : Set (Multiset ℤ))) := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun _ hi hj => h (eq_of_veq
      ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)))
  exact measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _)

theorem finite_tv (R L : Measure (Multiset ℤ)) [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {e : Finset ℤ → ℝ} {b : ℝ}
    (hm : ∀ S ∈ A, R.real {S.val} - e S ≤ L.real {S.val})
    (hn : ∀ S ∈ A, 0 ≤ e S) (he : ∑ S ∈ A, e S ≤ b) (D : Set (Multiset ℤ)) :
    R.real D ≤ L.real D + b + R.real (patterns A)ᶜ := by
  classical
  let C := A.filter (fun S => S.val ∈ D)
  have hs : C ⊆ A := filter_subset _ _
  have hu : D ⊆ patterns C ∪ (patterns A)ᶜ := by
    intro Y h
    by_cases h1 : Y ∈ patterns A
    · obtain ⟨S,ha,rfl⟩ := mem_patterns.mp h1
      exact .inl (mem_patterns.mpr ⟨S,mem_filter.mpr ⟨ha,h⟩,rfl⟩)
    exact .inr h1
  have hL : patterns C ⊆ D := by
    intro Y h
    obtain ⟨S,hS,rfl⟩ := mem_patterns.mp h
    exact (mem_filter.mp hS).2
  apply (measureReal_mono hu).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add ?_ le_rfl
  have h1 := sum_le_sum (s:=C) (fun S h => hm S (hs h))
  rw [sum_sub_distrib,←patterns_mass,←patterns_mass] at h1
  have h2 := (sum_le_sum_of_subset_of_nonneg hs (fun S h _ => hn S h)).trans he
  exact (sub_le_iff_le_add.mp h1).trans (add_le_add (measureReal_mono hL) h2)

theorem one_window [IsProbabilityMeasure Q] {x : ℝ}
    (hx : 2 ≤ x) (hw : ∀ i ∈ W, |(i:ℝ)| ≤ 2*x) (hm : W.card ≤ 5*x)
    (hB : 0 < B) (h : a*(1+B) ≤ 1) (hp : Sampled a P) (hq : Mimic B (fixed ha θ Q))
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (ht : ∀ S ∈ A, WindowTest a θ B x W S (u S)) (D : Set (Multiset ℤ)) :
    (retained P μ χ).real D ≤ (retained Q μ χ).real D + 2700 / x^17 +
      (retained P μ χ).real (patterns A)ᶜ := by
  let _ := hp.1
  have hp' := sampled_mimic hp ha h θ
  have he := lemma_6_4 hx hw hm hB hp' hp.2.1 hμ hc hb ht
  have hx' : 1 ≤ x := by linarith
  refine finite_tv _ _ (fun S hS =>
    (compare_one hx' hw hB hp' hq hμ hc hb (ht S hS)).2) ?_ he D
  intro S hS
  have hs := (ht S hS).sep hc hx' hw
  exact integral_nonneg fun Y => mul_nonneg zero_le_two
    (mul_nonneg (bonus_nn hs.nn S Y) (cost_nn S Y))

end Mimics.Pattern
