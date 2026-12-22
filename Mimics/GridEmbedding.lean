module

public import Mimics.Grid

@[expose] public section
/-! A measurable embedding for every real offset. No canonical fundamental
cell is needed when the grid is specified. -/
noncomputable section
open MeasureTheory Set Work2.Model
namespace Mimics

def readSite (a θ : ℝ) (C : Config) : Counts :=
  fun i => ⌊C.realCount {site a θ i}⌋₊

theorem readSite_meas (a θ : ℝ) : Measurable (readSite a θ) :=
  Measurable.of_eval fun i =>
    (Config.measurable_realCount (s := {site a θ i}) (measurableSet_singleton _)).nat_floor

theorem readSite_grid {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Function.LeftInverse (readSite a θ) (grid ha θ) := by
  intro N
  funext i
  simp [readSite, Config.realCount, Config.count_singleton]

theorem grid_range {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    range (grid ha θ) = {C : Config | C.count (range (site a θ))ᶜ = 0} := by
  ext C
  constructor
  · rintro ⟨N,rfl⟩
    simp [grid_count, Set.indicator]
  · intro hc
    let N : Counts := fun j => C.mult (site a θ j)
    refine ⟨N, ?_⟩
    have he : (grid ha θ N).mult = C.mult := by
      funext x
      by_cases hx : x ∈ range (site a θ)
      · obtain ⟨j,rfl⟩ := hx
        exact grid_at ha θ N j
      rw [grid_off ha θ N hx]
      have hle : C.count {x} ≤ C.count (range (site a θ))ᶜ := by
        rw [← C.countingMeasure_apply (measurableSet_singleton _),
            ← C.countingMeasure_apply (Set.countable_range _).measurableSet.compl]
        exact measure_mono (singleton_subset_iff.mpr hx)
      rw [C.count_singleton, show C.count (range (site a θ))ᶜ = 0 from hc] at hle
      exact_mod_cast (nonpos_iff_eq_zero.mp hle).symm
    apply Config.countingMeasure_injective
    simp only [Config.countingMeasure, he]

theorem embedding_grid {a : ℝ} (ha : 0 < a) (θ : ℝ) : MeasurableEmbedding (grid ha θ) := by
  refine MeasurableEmbedding.of_measurable_inverse
    ((grid_measurable ha).comp (measurable_const.prodMk measurable_id))
    ?_ (readSite_meas a θ) (readSite_grid ha θ)
  rw [grid_range]
  exact (Config.measurable_count (Set.countable_range _).measurableSet.compl)
    (measurableSet_singleton _)

end Mimics
