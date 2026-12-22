module

public import Mimics.MaskProfile

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}


theorem Mask.inside (K : Mask a B) (ha : 0 < a) {j : ℤ} (h : j ∈ win n) (k : ℕ) :
    (k:ℝ)^6 * (1 - K.profile (n+k) j) ≤ K.price := by
  have hm := K.band.sixth ha
  have ht : Summable (fun i => K.moment (j-i)) := (Equiv.subLeft j).summable_iff.mpr hm
  have hp := (K.row j).summable
  have he := hp.sum_add_tsum_subtype_compl (win (n+k))
  rw [(K.row j).tsum_eq] at he
  rw [show 1 - K.profile (n+k) j = ∑' i : {i // i ∉ win (n+k)}, K.p (j-i.val) from
    sub_eq_iff_eq_add.mpr (by rw [add_comm];exact he.symm),←tsum_mul_left]
  apply ((hp.subtype _).mul_left _).tsum_le_tsum
    (fun i => (K.far h i.property).1) (ht.subtype _) |>.trans
  exact (Summable.tsum_subtype_le (fun i => K.moment (j-i)) {i | i ∉ win (n+k)} (fun _ => K.moment_nn _) ht).trans_eq
    ((Equiv.subLeft j).tsum_eq K.moment)

theorem Mask.outside (K : Mask a B) (ha : 0 < a) {s : Finset ℤ}
    (he : ∀ j ∈ s, j ∉ win (n+k)) :
    (k:ℝ)^6 * ∑ j ∈ s, K.profile n j ≤ (win n).card * K.price := by
  have ht : Summable K.moment := K.band.sixth ha
  unfold Mask.profile
  rw [sum_comm,mul_sum]
  apply le_trans _ (show (∑ _ ∈ win n, K.price) ≤ _ by simp)
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  have hh : HasSum (fun j => K.moment (j-i)) K.price := (Equiv.subRight i).hasSum_iff.mpr ht.hasSum
  exact (sum_le_sum (fun j hj => (K.far hi (he j hj)).2)).trans
    ((hh.summable.sum_le_tsum _ (fun _ _ => K.moment_nn _)).trans_eq hh.tsum_eq)

theorem union_bound {α : Type*} [MeasurableSpace α] {R : Measure α} [IsFiniteMeasure R]
    (D : ℤ → Set α) {c : ℝ} (h : ∀ S : Finset ℤ, ∑ i ∈ S, R.real (D i) ≤ c) :
    R.real (⋃ i, D i) ≤ c := by
  have hm : Monotone (fun n => ⋃ i ∈ win n, D i) :=
    by
      intro n m h x hx
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i,win_mono h hi,hx⟩
  have he : (⋃ n, ⋃ i ∈ win n, D i) = ⋃ i, D i := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => Set.iUnion₂_subset fun i _ => Set.subset_iUnion _ _
    · apply Set.iUnion_subset
      intro i x hx
      exact Set.mem_iUnion.mpr ⟨i.natAbs,Set.mem_iUnion₂.mpr ⟨i,mem_win.mpr (by omega),hx⟩⟩
  rw [←he]
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top R _)).comp
    (tendsto_measure_iUnion_atTop hm)) (Eventually.of_forall fun n =>
      (measureReal_biUnion_finset_le _ D).trans (h _))

end Mimics.Pattern
