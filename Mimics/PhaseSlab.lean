module

public import Mimics.NoVacuum

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {J : Measure Joint} [IsProbabilityMeasure J]
  {ha : 0 < a}

open Set
def phaseSet (a v : ℝ) := {x : ℝ | Int.fract (x/a) < v}
def probe (a v : ℝ) (D : Set Counts) :=
  {C : Config | C.count (phaseSet a v) ≠ 0 ∧ readCounts a C ∈ D}

theorem probe_meas (a v : ℝ) {D : Set Counts} (hD : MeasurableSet D) :
    MeasurableSet (probe a v D) := by
  have hh : MeasurableSet (phaseSet a v) :=
    measurableSet_lt (measurable_id.div_const a).fract measurable_const
  exact ((measurableSet_eq_fun (Config.measurable_count hh) measurable_const).compl).inter
    (hD.preimage (readCounts_measurable a))

theorem hits (ha : 0 < a) (z v : ℝ) {N : Counts} (hn : ∃ j, N j ≠ 0) :
    (grid ha z N).count (phaseSet a v) ≠ 0 ↔ Int.fract z < v := by
  have he (j) : site a z j ∈ phaseSet a v ↔ Int.fract z < v := by
    simp only [phaseSet,mem_ofPred_eq,site,mul_div_cancel_left₀ _ ha.ne',Int.fract_intCast_add]
  rw [Config.count_ne_zero_iff]
  constructor
  · rintro ⟨x,hx,hh⟩
    have hg : x ∈ Set.range (site a z) := by
      by_contra h
      exact hh (grid_off ha z N h)
    obtain ⟨j,rfl⟩ := hg
    exact (he j).mp hx
  · intro h
    obtain ⟨j,hj⟩ := hn
    exact ⟨_,(he j).mpr h,by rwa [grid_at]⟩

theorem shifted_probe (ha : 0 < a) {u v : ℝ} (hu : 0 ≤ u) (hv : u+v ≤ 1)
    {p : Joint} (hz : p.1 ∈ Ico (0:ℝ) 1) (hn : ∃ j, p.2 j ≠ 0) (D : Set Counts) :
    move (-(a*u)) (seen ha p) ∈ probe a v D ↔ p ∈ Ico u (u+v) ×ˢ D := by
  change (grid ha p.1 p.2).translate _ ∈ _ ↔ _
  rw [translate_grid,neg_div,mul_div_cancel_left₀ _ ha.ne',← sub_eq_add_neg]
  simp only [probe,mem_ofPred_eq,hits ha _ _ hn,mem_prod,Set.mem_Ico]
  rcases le_or_gt u p.1 with he|he
  · have hz' : p.1-u ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith [hz.2]⟩
    rw [read_grid ha hz',Int.fract_eq_self.mpr hz',and_iff_right he]
    exact and_congr_left' (by constructor <;> intro h <;> linarith)
  · have hz' : p.1-u+1 ∈ Ico (0:ℝ) 1 ∨ v < 0 := by
      by_cases h : v < 0
      · exact .inr h
      exact .inl ⟨by linarith [hz.1],by linarith⟩
    have h : ¬ Int.fract (p.1-u) < v := by
      rcases hz' with h|h
      · rw [← Int.fract_add_one,Int.fract_eq_self.mpr h]
        linarith [hz.1]
      · linarith [Int.fract_nonneg (p.1-u)]
    simp [h,he.not_ge]

theorem slab_measure (d : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) {D : Set Counts} (hD : MeasurableSet D)
    {u v : ℝ} (hu : 0 ≤ u) (hv : u+v ≤ 1) :
    J (Ico u (u+v) ×ˢ D) = physical ha J (probe a v D) := by
  have hm : Measurable (seen ha) := grid_measurable ha
  have he : (physical ha J).map (move (-(a*u))) = physical ha J := by
    simpa only [Measure.map_id] using! hs (-(a*u))
  apply Eq.trans _ (congrArg (fun Q : Measure Config => Q (probe a v D)) he)
  change _ = ((J.map (seen ha)).map _ ) _
  rw [Measure.map_map (move _).measurable hm,Measure.map_apply
    ((move _).measurable.comp hm) (probe_meas _ _ hD)]
  apply measure_congr
  filter_upwards [hj,occupied d] with p hp hn
  exact (shifted_probe ha hu hv hp hn D).symm

end Mimics.Alignment
