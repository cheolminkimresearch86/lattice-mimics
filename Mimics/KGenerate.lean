module

public import Mimics.KObservable

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open MeasurableSpace
variable {Ω : Type} [MeasurableSpace Ω] (Z : Ω → Config)
  (h : ∀ u v, Measurable (fun x => (Z x).realCount (Set.Icc u v)))
include h

theorem window_count (u v : ℝ) : Measurable (fun x => (Z x).countingMeasure (Set.Icc u v)) := by
  have he : ∀ x, (Z x).countingMeasure (Set.Icc u v) =
      ENNReal.ofReal ((Z x).realCount (Set.Icc u v)) := by
    intro x
    rw [Config.countingMeasure_apply _ measurableSet_Icc,count_localN,realCount_localN]
    simp
  simp_rw [he]
  exact (h u v).ennreal_ofReal

theorem measured_part (u v : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    Measurable (fun x => (Z x).countingMeasure (s ∩ Set.Icc u v)) := by
  let I := Set.Icc u v
  have hi : MeasurableSet I := measurableSet_Icc
  have hf (x : Ω) : (Z x).countingMeasure I ≠ ∞ := by
    rw [Config.countingMeasure_apply _ hi]
    simp [I,count_localN]
  refine induction_on_inter
    (C:=fun s _ => Measurable (fun x => (Z x).countingMeasure (s ∩ I)))
    (BorelSpace.measurable_eq (α:=ℝ) |>.trans (borel_eq_generateFrom_Icc ℝ))
    (isPiSystem_Icc id id) ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro _ ⟨a,b,_,rfl⟩
    simp only [I,Set.Icc_inter_Icc]
    exact window_count Z h _ _
  · intro t ht ih
    have eq (x : Ω) : (Z x).countingMeasure (tᶜ ∩ I) =
        (Z x).countingMeasure I - (Z x).countingMeasure (t ∩ I) := by
      rw [show tᶜ ∩ I = I \ (t ∩ I) by ext; simp; tauto]
      exact measure_sdiff Set.inter_subset_right (ht.inter hi).nullMeasurableSet
        (ne_top_of_le_ne_top (hf x) (measure_mono Set.inter_subset_right))
    simp_rw [eq]
    exact (window_count Z h _ _).sub ih
  · intro f hd hm ih
    have dis : Pairwise (Function.onFun Disjoint (fun j => f j ∩ I)) :=
      fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left
    simp only [Set.iUnion_inter,measure_iUnion dis (fun j => (hm j).inter hi)]
    exact Measurable.tsum ih

theorem config_meas : Measurable Z := by
  apply (Config.measurable_iff_countingMeasure _).mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let F (n : ℕ) := s ∩ Set.Icc (-(n:ℝ)) (n:ℝ)
  have hm : Monotone F := by
    intro m n hmn
    have hmn' : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
    exact Set.inter_subset_inter_right _ (Set.Icc_subset_Icc (neg_le_neg hmn') hmn')
  have he : (⋃ n, F n) = s := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) ?_
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact Set.mem_iUnion.mpr ⟨n,hx,abs_le.mp hn.le⟩
  have eq (x : Ω) : (Z x).countingMeasure s = ⨆ n, (Z x).countingMeasure (F n) :=
    (congrArg (Z x).countingMeasure he.symm).trans hm.measure_iUnion
  simp_rw [eq]
  exact Measurable.iSup (fun _ => measured_part Z h _ _ s hs)

end Mimics.HalfTest
