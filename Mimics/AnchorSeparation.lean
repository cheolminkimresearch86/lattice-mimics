module

public import Mimics.AnchorObservable

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts} {c : Coeff}

theorem as_word (c : Coeff) (N : Counts) :
    ∃ U : Piece, base c N = base c (word U.val) := by
  let T := triple.filter fun i => N i = 1
  refine ⟨⟨T,mem_powerset.mpr (filter_subset _ _)⟩,sum_congr rfl fun S _ => ?_⟩
  have he : N ∈ Binary.occupied S.val ↔ word T ∈ Binary.occupied S.val := by
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp [word,T,mem_powerset.mp S.property hi]
  by_cases hn : N ∈ Binary.occupied S.val
  · rw [Set.indicator_of_mem hn,Set.indicator_of_mem (he.mp hn)]
  · rw [Set.indicator_of_notMem hn,Set.indicator_of_notMem (he.not.mp hn)]

theorem changing_word [IsProbabilityMeasure P] (h : balanced P c) (hc : ∃ S, c S ≠ 0) :
    ∃ N : Counts, (∀ j, N j ≤ 1) ∧ base c N ≠ base c (shift 1 N) := by
  by_contra! hs
  have hw (S : Piece) : base c (word S.val) = base c (word ∅) := by
    have h1 (j) : word S.val j ≤ 1 := by unfold word; split <;> decide
    rw [hs _ h1,hs (shift 1 (word S.val)) (fun j => h1 (j+1)),
      hs (shift 1 (shift 1 (word S.val))) (fun j => h1 (j+1+1))]
    apply determined
    intro i hi
    have hn : i+1+1+1 ∉ S.val := by
      intro h'
      have he := mem_powerset.mp S.property h'
      simp [triple] at hi he
      omega
    simp only [shift,word,ite_eq_right hn,notMem_empty,↓reduceIte]
  have he : base c = fun _ => base c (word ∅) := by
    funext N
    obtain ⟨S,hS⟩ := as_word c N
    exact hS.trans (hw S)
  have hz := base_zero h
  rw [he,integral_const] at hz
  have h0 : base c (word ∅) = 0 := by simpa using hz
  obtain ⟨S,hS⟩ := hc
  exact hS (coefficients_zero (fun T => (hw T).trans h0) S)

theorem separating_event (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (h : balanced P c) (hc : ∃ S, c S ≠ 0) :
    ∃ (D : Set Counts) (s t : ℝ), MeasurableSet D ∧ 0 < P.real D ∧ s ≠ t ∧
      ∀ N ∈ D, base c N = s ∧ base c (shift 1 N) = t := by
  let _ := hp.1
  obtain ⟨N,hn,hne⟩ := changing_word h hc
  let R := triple ∪ triple.image (fun i => i+1)
  let U := (univ : Finset R).filter (fun i => N i.val = 1)
  let D := {M : Counts | ∀ i : R, M i.val = if i ∈ U then 1 else 0}
  have hd : MeasurableSet D := by
    simp only [D,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i.val (measurableSet_singleton _)
  refine ⟨D,_,_,hd,Binary.counts_full_support ha hp _ Subtype.val_injective U,hne,?_⟩
  intro M hm
  have he (j : ℤ) (hj : j ∈ R) : M j = N j := by
    have hM := hm ⟨j,hj⟩
    simp [U] at hM
    have := hn j
    split at hM <;> omega
  exact ⟨determined c (fun i hi => he i (mem_union_left _ hi)),
    determined c (fun i hi => he (i+1) (mem_union_right _ (mem_image_of_mem _ hi)))⟩

end Mimics.Coupling
