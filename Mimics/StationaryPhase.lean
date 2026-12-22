module

public import Mimics.SlabAdd
public import Mimics.LinearCDF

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
theorem slab_mass (d : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) {D : Set Counts} (hD : MeasurableSet D)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) :
    J (Ico u v ×ˢ D) = ENNReal.ofReal (v-u) * (J.map Prod.snd) D := by
  rcases le_total u v with huv | huv
  · let f (t : ℝ) := J.real (Set.Ico 0 t ×ˢ D)
    have hm : Monotone f := fun _ _ h =>
      measureReal_mono (Set.prod_mono (Set.Ico_subset_Ico_right h) (Set.Subset.refl _))
    have hl := cdf_linear hm (fun _ _ hx hy hz => slab_linear d hj hs hD hx hy hz)
      (show v-u ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr huv,by linarith⟩)
    have he := slab_eq d hj hs hD hu (v := v-u) (by linarith)
    rw [add_sub_cancel] at he
    rw [he,← slab_total hj hD]
    have ho := congrArg ENNReal.ofReal hl
    unfold f at ho
    rwa [ENNReal.ofReal_mul (sub_nonneg.mpr huv),ofReal_measureReal,ofReal_measureReal] at ho
  · simp [Set.Ico_eq_empty_of_le huv,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr huv)]

theorem stationary_phase (d : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) : J = uniform.prod (J.map Prod.snd) := by
  let Q := uniform.prod (J.map Prod.snd)
  apply Measure.ext_prod
  intro A D hA hD
  have he : sliceLaw J D = sliceLaw Q D := by
    have : IsFiniteMeasure (sliceLaw J D) := by unfold sliceLaw;infer_instance
    apply Measure.ext_of_Ico
    intro x y _
    rw [slice_apply J D measurableSet_Ico,slice_apply Q D measurableSet_Ico,
      slab_clip hj,slab_mass d hj hs hD (le_max_right _ _) (min_le_right _ _)]
    unfold Q uniform
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ico,Set.Ico_inter_Ico,
      Real.volume_Ico]
  exact (slice_apply J D hA).symm.trans ((congrArg (fun m : Measure ℝ => m A) he).trans
    (slice_apply Q D hA))

theorem uniform_phase : Phase uniform := by
  refine ⟨⟨?_⟩,ae_restrict_mem measurableSet_Ico⟩
  simp [uniform,Real.volume_Ico]

end Mimics.Alignment
