module

public import Work2.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Relabelling a locally finite family of occurrences preserves its atomic measure
and every factorial sum. The names attached to occurrences may be arbitrary. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Work2.Model.Config

variable {L : Type*} (pos : L → ℝ)

def LocallyFiniteLabels : Prop := ∀ a b : ℝ, (pos ⁻¹' Icc a b).Finite

theorem fiber_finite (hl : LocallyFiniteLabels pos) (x : ℝ) :
    {l | pos l = x}.Finite := by
  apply (hl x x).subset
  intro l (h : pos l = x)
  simp [h]

/-- Descend any locally finite label family to its unlabeled configuration. -/
def ofLabels (hl : LocallyFiniteLabels pos) : Config where
  mult x := {l | pos l = x}.ncard
  locallyFinite a b := by
    apply ((hl a b).image pos).subset
    rintro x ⟨hx, hpos⟩
    obtain ⟨l, hlx⟩ := (Set.ncard_pos (fiber_finite pos hl x)).mp (Nat.pos_of_ne_zero hpos)
    change pos l = x at hlx
    exact ⟨l, by simpa only [mem_preimage, hlx] using hx, hlx⟩

def occurrenceEquiv (hl : LocallyFiniteLabels pos) : L ≃ (ofLabels pos hl).Label :=
  (Equiv.sigmaFiberEquiv pos).symm.trans (Equiv.sigmaCongrRight (fun x => by
    letI : Finite {l // pos l = x} := (fiber_finite pos hl x).to_subtype
    exact Finite.equivFinOfCardEq (Nat.card_coe_set_eq {l | pos l = x})))

@[simp] theorem occurrenceEquiv_position (hl : LocallyFiniteLabels pos) (l : L) :
    (occurrenceEquiv pos hl l).1 = pos l := rfl

theorem factorialSum_ofLabels (hl : LocallyFiniteLabels pos) {n : ℕ}
    (F : Coordinates n → ℂ) :
    (ofLabels pos hl).factorialSum F =
    ∑' l : Fin n ↪ L, F (fun i => pos (l i)) := by
  unfold factorialSum
  symm
  exact ((Equiv.refl (Fin n)).embeddingCongr (occurrenceEquiv pos hl)).tsum_eq
    (fun l => F (fun i => (l i).1))

/-- Count at any set equals the corresponding sum over canonical occurrence labels. -/
theorem count_eq_labelSum (C : Config) (s : Set ℝ) :
    C.count s = ∑' l : C.Label, s.indicator (fun _ => (1 : ℝ≥0∞)) l.1 := by
  classical
  rw [ENNReal.tsum_sigma']
  unfold count
  apply tsum_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx, tsum_fintype]

theorem count_ofLabels (hl : LocallyFiniteLabels pos) (s : Set ℝ) :
    (ofLabels pos hl).count s = ∑' l : L, s.indicator (fun _ => (1 : ℝ≥0∞)) (pos l) := by
  rw [count_eq_labelSum]
  exact ((occurrenceEquiv pos hl).tsum_eq
    (fun l => s.indicator (fun _ => (1 : ℝ≥0∞)) l.1)).symm

theorem countingMeasure_ofLabels (hl : LocallyFiniteLabels pos) :
    (ofLabels pos hl).countingMeasure = Measure.sum (fun l : L => Measure.dirac (pos l)) := by
  ext s hs
  rw [countingMeasure_apply _ hs, count_ofLabels, Measure.sum_apply _ hs]
  apply tsum_congr
  intro l
  rw [Measure.dirac_apply]
  rfl

theorem countingMeasure_eq_labelSum (C : Config) :
    C.countingMeasure = Measure.sum (fun l : C.Label => Measure.dirac l.1) := by
  ext s hs
  rw [countingMeasure_apply _ hs, count_eq_labelSum, Measure.sum_apply _ hs]
  apply tsum_congr
  intro l
  rw [Measure.dirac_apply]
  rfl

theorem lintegral_countingMeasure (C : Config) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂C.countingMeasure = ∑' l : C.Label, f l.1 := by
  simp [countingMeasure_eq_labelSum, lintegral_sum_measure]

/-- The ordinary product of counting measures counts all ordered pairs, even
when the two entries have the same label. -/
theorem rawPairs_eq_integral (C : Config) (s : Set ℝ) :
    C.rawPairs s = ∫⁻ x, ∫⁻ y,
      (Ico (0 : ℝ) 1).indicator (fun u => s.indicator (fun _ => (1 : ℝ≥0∞)) (y-u)) x
      ∂C.countingMeasure ∂C.countingMeasure := by
  classical
  unfold rawPairs
  rw [ENNReal.tsum_prod', lintegral_countingMeasure]
  apply tsum_congr
  intro l
  rw [lintegral_countingMeasure]
  apply tsum_congr
  intro k
  by_cases hx : l.1 ∈ Ico (0 : ℝ) 1 <;>
    by_cases hg : k.1 - l.1 ∈ s <;> simp [hx, hg, Set.indicator]

theorem halfSine_sq_le_one (j : ℤ) : Work2.halfSine j ^ 2 ≤ 1 := by
  let x : ℝ := (j : ℝ) / 2
  by_cases hx : x = 0
  · change Work2.sineKernel x ^ 2 ≤ 1
    simp [hx]
  have hpos : |Real.pi * x| > 0 := abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hx)
  have hs : |Work2.sineKernel x| ≤ 1 := by
    rw [Work2.sineKernel_of_ne_zero hx, abs_div, div_le_iff₀ hpos, one_mul]
    exact Real.abs_sin_le_abs
  change Work2.sineKernel x ^ 2 ≤ 1
  nlinarith [sq_abs (Work2.sineKernel x),
    mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (abs_nonneg (Work2.sineKernel x)) zero_le_one)]

theorem pairWeight_toReal (j : ℤ) :
    (ENNReal.ofReal ((1 - (Work2.halfSine j)^2) / 2)).toReal =
    (1 - (Work2.halfSine j)^2) / 2 := by
  exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (halfSine_sq_le_one j)) (by norm_num))

/-- The pulled-back sigma-algebra makes the configuration and its counting measure
interchangeable as random elements. -/
theorem measurable_iff_countingMeasure {Ω : Type*} [MeasurableSpace Ω] (X : Ω → Config) :
    Measurable X ↔ Measurable (fun ω => (X ω).countingMeasure) := by
  constructor
  · exact fun h => measurable_countingMeasure.comp h
  · intro h s hs
    obtain ⟨v, hv, rfl⟩ := hs
    exact h hv

theorem ofLabels_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Type*}
    (loc : ∀ ω, A ω → ℝ) (hfin : ∀ ω, LocallyFiniteLabels (loc ω))
    (h : Measurable (fun ω => Measure.sum (fun l : A ω => Measure.dirac (loc ω l)))) :
    Measurable (fun ω => ofLabels (loc ω) (hfin ω)) := by
  apply (measurable_iff_countingMeasure _).2
  simpa only [countingMeasure_ofLabels] using h

theorem countingMeasure_injective : Function.Injective countingMeasure := by
  intro C D h
  have hm : C.mult = D.mult := by
    funext x
    have he := congrArg (fun μ : Measure ℝ => μ {x}) h
    change C.countingMeasure {x} = D.countingMeasure {x} at he
    rw [countingMeasure_apply _ (measurableSet_singleton x), countingMeasure_apply _ (measurableSet_singleton x), count_singleton, count_singleton] at he
    exact_mod_cast he
  cases C
  cases D
  congr

theorem count_Icc_ne_top (C : Config) (a b : ℝ) : C.count (Icc a b) ≠ ∞ := by
  classical
  let t := (C.locallyFinite a b).toFinset
  unfold count
  rw [tsum_eq_sum (s := t)]
  · apply ENNReal.sum_ne_top.mpr
    intro x hx
    split <;> simp
  · intro x hx
    by_cases h : x ∈ Icc a b
    · have hz : C.mult x = 0 := by
        by_contra hn
        exact hx ((C.locallyFinite a b).mem_toFinset.mpr ⟨h, hn⟩)
      simp [h, hz]
    · simp [h]

instance (C : Config) : IsLocallyFiniteMeasure C.countingMeasure where
  finiteAtNhds x := by
    refine ⟨Icc (x-1) (x+1), ?_, ?_⟩
    · exact Icc_mem_nhds (by linarith) (by linarith)
    · rw [countingMeasure_apply _ measurableSet_Icc]
      exact lt_top_iff_ne_top.mpr (count_Icc_ne_top _ _ _)

end Work2.Model.Config

#print axioms Work2.Model.Config.fiber_finite
#print axioms Work2.Model.Config.factorialSum_ofLabels
#print axioms Work2.Model.Config.count_eq_labelSum
#print axioms Work2.Model.Config.count_ofLabels
#print axioms Work2.Model.Config.countingMeasure_ofLabels
#print axioms Work2.Model.Config.countingMeasure_eq_labelSum
#print axioms Work2.Model.Config.lintegral_countingMeasure
#print axioms Work2.Model.Config.rawPairs_eq_integral
#print axioms Work2.Model.Config.halfSine_sq_le_one
#print axioms Work2.Model.Config.pairWeight_toReal
#print axioms Work2.Model.Config.measurable_iff_countingMeasure
#print axioms Work2.Model.Config.ofLabels_measurable
#print axioms Work2.Model.Config.countingMeasure_injective
#print axioms Work2.Model.Config.count_Icc_ne_top
