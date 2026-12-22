module

public import Mimics.AlignmentSpec
public import Mimics.AlignedOrder

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Set
namespace Mimics

open Alignment
variable {a B : ℝ} {r : ℕ} {ha : 0 < a} {J : Measure Joint}

theorem seriesAt_eq (a : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (n : ℤ) (C : Config) :
    seriesAt a F n C = stat F (loc a 0 n) C := by
  unfold seriesAt stat
  congr 1
  funext x
  rw [translated_apply]
  congr 1
  funext i
  simp [loc,sub_eq_add_neg]

theorem observed_eq (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) (n : ℤ) :
    observedError ha F n = centered F (loc a 0 n) ∘ seen ha := by
  funext p
  rw [observedError,seriesAt_eq]
  rfl

theorem aligned_eq (ha : 0 < a) (J : Measure Joint)
    (F : SchwartzMap (Coordinates r) ℂ) (n : ℤ) :
    alignedError ha J F n = defect ha J F (loc a 0 n) := by
  rw [alignedError]
  simp_rw [seriesAt_eq]
  rfl

theorem frames (hB : 0 < B) (hr : 0 < r)
    (h : Through B (physical ha J) (2*r)) :
    Frame B r J (seen ha) ∧ Frame B 1 J (seen ha) := by
  exact ⟨⟨grid_measurable ha,hB,hr,h r hr (by omega),h (r+r) (by omega) (by omega)⟩,
    ⟨grid_measurable ha,hB,zero_lt_one,h 1 le_rfl (by omega),h (1+1) (by decide) (by omega)⟩⟩

theorem bessel_goal : BesselGoal := by
  intro a B ha hB r hr F hf
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  refine ⟨besselCost a g F,besselCost_nn _ _ _,?_⟩
  intro J hj h
  let _ := hj.1
  have d := (frames hB hr h).1
  have hl (n : ℤ) : MemLp (observedError ha F n) 2 J := by
    let _ := d.prob
    rw [observed_eq]
    exact (centered_L2 hB hr d.one d.two F _).comp_measurePreserving d.mp
  refine ⟨hl,?_⟩
  intro H hH
  refine ⟨fun n => hH.integrable_mul (hl n),?_⟩
  simp_rw [observed_eq]
  exact any_multiplier d.meas ha hB hr d.one d.two g hf 0 hH

theorem phase_marginal (hj : JointLaw J) : Phase (J.map Prod.fst) := by
  let _ := hj.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hj.1,?_⟩
  exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ico).mpr hj.2

theorem product_conclusion (hj : JointLaw J) (d : Frame B r J (seen ha)) (hp : ProductPhase J) :
    (∀ F : SchwartzMap (Coordinates r) ℂ, Box B F → ∀ t, defect ha J F t = 0) ∧
    AtOrder B (fixed ha 0 (J.map Prod.snd)) r := by
  let _ := hj.1
  have hn := phase_marginal hj
  let _ := hn.1
  let _ := snd_probability J
  unfold ProductPhase at hp
  have hd : Frame B r ((J.map Prod.fst).prod (J.map Prod.snd)) (seen ha) := by rwa [← hp]
  refine ⟨?_,independent_order hd hn.2⟩
  intro F hf t
  rw [hp]
  exact independent_zero hd hn.2 hf t

end Mimics
