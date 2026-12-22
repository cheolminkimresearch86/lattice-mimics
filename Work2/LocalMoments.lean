module

public import Work2.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section
open MeasureTheory
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Config}

theorem LocalMoment.lower (hX : Measurable X) {k r : ℕ} (hkr : k ≤ r)
    (hm : LocalMoment P X r) : LocalMoment P X k := by
  intro a b
  have h := (Config.measurable_realCount (s := Set.Icc a b) measurableSet_Icc).comp hX
  apply ((integrable_const (1:ℝ)).add (hm a b)).mono' (h.pow_const k).aestronglyMeasurable
  apply ae_of_all
  intro ω
  let x := (X ω).realCount (Set.Icc a b)
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  change ‖x^k‖ ≤ 1 + x^r
  rw [Real.norm_of_nonneg (pow_nonneg hx _)]
  rcases le_total 1 x with hb|hb
  · linarith [pow_le_pow_right₀ hb hkr]
  · linarith [(pow_le_one₀ hx hb : x^k ≤ 1), pow_nonneg hx r]
end Work2.Model
