module

public import Work2.Anchoring
public import Work2.Confinement
public import Work2.Windows

@[expose] public section

/-! Discharge the occupation-law stationarity and moment inputs of confinement
from the original real configuration law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model

theorem Config.count_Icc_lt_top (C : Config) (a b : ℝ) : C.count (Icc a b) < ⊤ := by
  classical
  unfold Config.count
  rw [tsum_eq_sum (s := (C.locallyFinite a b).toFinset)]
  · exact ENNReal.sum_lt_top.mpr fun x _ => by split_ifs <;> simp
  · intro x hx
    simp only [Finite.mem_toFinset, mem_setOf_eq] at hx
    by_cases h : x ∈ Icc a b
    · simp [h, not_not.mp (fun hh => hx ⟨h, hh⟩)]
    · simp [h]

def occupationLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Config) :
    Measure (ℤ → ℕ) := P.map (Config.occupation ∘ X)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem occupationLaw_invariant (hX : Measurable X) (hs : Stationary P X) (k : ℤ) :
    MeasurePreserving (Work2.Windows.siteShift k) (occupationLaw P X) (occupationLaw P X) := by
  have hm : Measurable (Work2.Windows.siteShift k) :=
    Measurable.of_eval fun j => measurable_pi_apply (k+j)
  refine ⟨hm, ?_⟩
  rw [occupationLaw, Measure.map_map hm (Config.measurable_occupation.comp hX)]
  have he := occupation_stationary hX hs (-k)
  change P.map (fun ω j => (X ω).occupation (k+j)) = P.map (fun ω => (X ω).occupation)
  simpa only [sub_neg_eq_add, add_comm] using he

theorem occupationLaw_moment (hX : Measurable X) {k : ℕ} (hm : LocalMoment P X k) (j : ℤ) :
    Integrable (fun N : ℤ → ℕ => (N j : ℝ)^k) (occupationLaw P X) := by
  have hmeas : Measurable (fun N : ℤ → ℕ => (N j : ℝ)^k) :=
    ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_pi_apply j)).pow_const _
  apply (integrable_map_measure hmeas.aestronglyMeasurable
      (Config.measurable_occupation.comp hX).aemeasurable).mpr
  apply (hm ((j:ℝ)/2) ((j:ℝ)/2+1/2)).mono'
    (hmeas.comp (Config.measurable_occupation.comp hX)).aestronglyMeasurable
  apply ae_of_all
  intro ω
  change ‖((X ω).occupation j : ℝ)^k‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  apply le_trans (Nat.floor_le (ENNReal.toReal_nonneg))
  apply ENNReal.toReal_mono (Config.count_Icc_lt_top _ _ _).ne
  unfold Config.halfCell
  rw [← Config.countingMeasure_apply _ measurableSet_Icc,
    ← Config.countingMeasure_apply _ measurableSet_Ico]
  exact measure_mono Ico_subset_Icc_self

theorem confinement_from_anchored_identity (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 3) (hz : HasSum (Work2.triangleTerm (occupationLaw P X)) 0) :
    ∀ᵐ ω ∂P, (∀ i, (X ω).occupation i ≤ 2) ∧
      (∀ i j, 2 ≤ (X ω).occupation i → (j-i)%2 = 1 → (X ω).occupation j = 0) := by
  have h := Work2.ae_confinement_of_triangle _ (occupationLaw_invariant hX hs) hz (occupationLaw_moment hX hm)
  exact ae_of_ae_map (Config.measurable_occupation.comp hX).aemeasurable h

end Work2.Model
