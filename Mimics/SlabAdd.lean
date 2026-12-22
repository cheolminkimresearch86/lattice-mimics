module

public import Mimics.PhaseSlab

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

theorem slab_eq (d : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) {D : Set Counts} (hD : MeasurableSet D)
    {u v : ℝ} (hu : 0 ≤ u) (hv : u+v ≤ 1) :
    J (Ico u (u+v) ×ˢ D) = J (Ico 0 v ×ˢ D) := by
  rw [slab_measure d hj hs hD hu hv]
  simpa using (slab_measure d hj hs hD (u := 0) (v := v) le_rfl (by linarith)).symm

theorem slab_linear (d : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) {D : Set Counts} (hD : MeasurableSet D)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y ≤ 1) :
    J.real (Ico 0 (x+y) ×ˢ D) = J.real (Ico 0 x ×ˢ D) + J.real (Ico 0 y ×ˢ D) := by
  have hd : Disjoint (Ico 0 x ×ˢ D) (Ico x (x+y) ×ˢ D) :=
    Set.disjoint_left.mpr fun _ h g => (not_lt_of_ge g.1.1) h.1.2
  rw [← Set.Ico_union_Ico_eq_Ico hx (le_add_of_nonneg_right hy),Set.union_prod,
    measureReal_union hd (measurableSet_Ico.prod hD)]
  simp only [measureReal_def,slab_eq d hj hs hD hx hz]

omit [IsProbabilityMeasure J] in
theorem slab_clip (hj : unitPh J) (D : Set Counts) (x y : ℝ) :
    J (Ico x y ×ˢ D) = J (Ico (max x 0) (min y 1) ×ˢ D) := by
  apply measure_congr
  filter_upwards [hj] with p hp
  simp only [mem_prod,Set.mem_Ico,max_le_iff,lt_min_iff,hp.1,hp.2,and_true]

omit [IsProbabilityMeasure J] in
theorem slab_total (hj : unitPh J) {D : Set Counts} (hD : MeasurableSet D) :
    J (Set.Ico (0:ℝ) 1 ×ˢ D) = (J.map Prod.snd) D := by
  rw [Measure.map_apply measurable_snd hD]
  apply measure_congr
  filter_upwards [hj] with p hp
  simp only [mem_prod,hp,true_and,Set.mem_preimage]

def sliceLaw (J : Measure Joint) (D : Set Counts) : Measure ℝ :=
  (J.restrict (Prod.snd ⁻¹' D)).map Prod.fst

theorem slice_apply (J : Measure Joint) (D : Set Counts) {A : Set ℝ} (hA : MeasurableSet A) :
    sliceLaw J D A = J (A ×ˢ D) := by
  rw [sliceLaw,Measure.map_apply measurable_fst hA,Measure.restrict_apply (hA.preimage measurable_fst)]
  rfl

end Mimics.Alignment
