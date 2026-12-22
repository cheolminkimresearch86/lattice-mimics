module

public import Mimics.Sample

@[expose] public section
/-! Consequences already available on the existence side of Theorem A.
The necessary bounds for arbitrary competitors do not enter here. -/
noncomputable section
open MeasureTheory Set Work2.Model
namespace Mimics
variable {a B : ℝ}

theorem empty_cell (ha : 0 < a) (P : Measure Counts) :
    PrescribedHole (fixed ha 0 P) 0 a := by
  apply (embedding_grid ha 0).ae_map_iff.mpr
  apply ae_of_all
  intro N
  rw [grid_count]
  apply tsum_eq_zero_iff.mpr
  intro j
  apply indicator_of_notMem
  rintro ⟨hl,hu⟩
  simp only [site, add_zero] at hl hu
  have hl' : (0 : ℝ) < j := pos_of_mul_pos_right hl ha.le
  have hu' : (j : ℝ) < 1 := (mul_lt_mul_iff_right₀ ha).mp (by simpa using hu)
  have h1 : (0 : ℤ) < j := by exact_mod_cast hl'
  have h2 : j < (1 : ℤ) := by exact_mod_cast hu'
  omega

theorem attained_hole (hB : 0 < B) :
    ∃ X, Mimic B X ∧ PrescribedHole X 0 (1/(1+B)) := by
  have ha : 0 < 1/(1+B) := by positivity
  have hw : 1/(1+B) * (1+B) ≤ 1 := (div_mul_cancel₀ _ (by positivity : 1+B ≠ 0)).le
  obtain ⟨P,_,hp⟩ := admissible_fixed ha hB hw
  exact ⟨_, hp 0, empty_cell ha P⟩

theorem joint_fixed (ha : 0 < a) {θ : ℝ} (ht : θ ∈ Ico (0 : ℝ) 1)
    {P : Measure Counts} (hp : IsProbabilityMeasure P) :
    ∃ J, JointLaw J ∧ physical ha J = fixed ha θ P := by
  let f : Counts → Joint := fun N => (θ,N)
  have hm : Measurable f := measurable_const.prodMk measurable_id
  refine ⟨P.map f, ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp, ?_⟩, ?_⟩
  · exact (ae_map_iff hm.aemeasurable (measurable_fst measurableSet_Ico)).mpr
      (ae_of_all _ fun _ => ht)
  · rw [physical, Measure.map_map (grid_measurable ha) hm]
    rfl

theorem existence_direction (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1) :
    (∃ J, JointLaw J ∧ Mimic B (physical ha J)) ∧
    (∀ θ ∈ Ico (0 : ℝ) 1, ∃ Q, IsProbabilityMeasure Q ∧ Mimic B (fixed ha θ Q)) := by
  obtain ⟨P,hp,h⟩ := admissible_fixed ha hB hw
  obtain ⟨J,hj,he⟩ := joint_fixed ha (left_mem_Ico.mpr zero_lt_one) hp.1
  exact ⟨⟨J,hj,he.symm ▸ h 0⟩, fun θ _ => ⟨P,hp.1,h θ⟩⟩

end Mimics
