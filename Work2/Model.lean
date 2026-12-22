module

public import Work2.Sine
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! Configurations, occurrence labels and the hypotheses of Theorem 1.
The last definition is its target proposition; it has no asserted proof. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Work2.Model

/-- A locally finite configuration, specified by its multiplicity at each location. -/
structure Config where
  mult : ℝ → ℕ
  locallyFinite : ∀ a b : ℝ, {x | x ∈ Icc a b ∧ mult x ≠ 0}.Finite

namespace Config

/-- Different indices in a fiber describe different occurrences at the same location. -/
abbrev Label (C : Config) := (x : ℝ) × Fin (C.mult x)

def Simple (C : Config) : Prop := ∀ x, C.mult x ≤ 1

theorem simple_iff_position_injective (C : Config) :
    C.Simple ↔ Function.Injective (fun l : C.Label => l.1) := by
  constructor
  · intro hs a b hab
    obtain ⟨x, i⟩ := a
    obtain ⟨y, j⟩ := b
    change x = y at hab
    subst y
    have hi : i.val < C.mult x := i.isLt
    have hj : j.val < C.mult x := j.isLt
    have hx := hs x
    have hij : i = j := Fin.ext (by omega)
    rw [hij]
  · intro hinj x
    by_contra! hx
    let i : Fin (C.mult x) := ⟨0, by omega⟩
    let j : Fin (C.mult x) := ⟨1, hx⟩
    have he := hinj (a₁ := (⟨x, i⟩ : C.Label)) (a₂ := ⟨x, j⟩) rfl
    have := congrArg (fun u : C.Label => (u.2 : ℕ)) he
    exact Nat.zero_ne_one this

/-- The number of ordered lists of distinct occurrences at one site. -/
theorem repeatedSiteTuples (C : Config) (x : ℝ) (r : ℕ) :
    Fintype.card (Fin r ↪ Fin (C.mult x)) = (C.mult x).descFactorial r := by
  simp [Fintype.card_embedding_eq]

/-- Evaluation of a configuration on a spatial set, with multiplicities. -/
def count (C : Config) (s : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' x : ℝ, if x ∈ s then (C.mult x : ℝ≥0∞) else 0

def realCount (C : Config) (s : Set ℝ) : ℝ := (C.count s).toReal

def countingMeasure (C : Config) : Measure ℝ :=
  Measure.sum (fun x : ℝ => (C.mult x : ℝ≥0∞) • Measure.dirac x)

theorem countingMeasure_apply (C : Config) {s : Set ℝ} (hs : MeasurableSet s) :
    C.countingMeasure s = C.count s := by
  classical
  rw [countingMeasure, Measure.sum_apply _ hs]
  unfold count
  apply tsum_congr
  intro x
  by_cases hx : x ∈ s <;> simp [Measure.smul_apply, Set.indicator, hx]

theorem count_singleton (C : Config) (x : ℝ) :
    C.count {x} = (C.mult x : ℝ≥0∞) := by
  classical
  unfold count
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

/-- The ordinary evaluation sigma-algebra of counting measures. -/
instance : MeasurableSpace Config :=
  (inferInstance : MeasurableSpace (Measure ℝ)).comap countingMeasure

theorem measurable_countingMeasure : Measurable countingMeasure :=
  comap_measurable _

theorem measurable_count {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun C : Config => C.count s) := by
  have h : Measurable (fun C : Config => C.countingMeasure s) :=
    (Measure.measurable_coe hs).comp measurable_countingMeasure
  simpa only [countingMeasure_apply _ hs] using h

theorem measurable_realCount {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun C : Config => C.realCount s) :=
  ENNReal.measurable_toReal.comp (measurable_count hs)

/-- Positive translation sends an occurrence at x to one at x+t. -/
def translate (C : Config) (t : ℝ) : Config where
  mult x := C.mult (x - t)
  locallyFinite a b := by
    apply ((C.locallyFinite (a - t) (b - t)).image (fun x : ℝ => x + t)).subset
    rintro x ⟨⟨ha, hb⟩, hpos⟩
    exact ⟨x - t, ⟨⟨sub_le_sub_right ha t, sub_le_sub_right hb t⟩, hpos⟩, sub_add_cancel _ _⟩

theorem count_translate (C : Config) (t : ℝ) (s : Set ℝ) :
    (C.translate t).count s = C.count ((fun x : ℝ => x + t) ⁻¹' s) := by
  classical
  unfold count
  rw [← (Equiv.addRight t).tsum_eq
    (fun x : ℝ => if x ∈ s then ((C.translate t).mult x : ℝ≥0∞) else 0)]
  apply tsum_congr
  intro x
  change (if x + t ∈ s then (C.mult (x + t - t) : ℝ≥0∞) else 0) = _
  simp

theorem measurable_translate (t : ℝ) : Measurable (fun C : Config => C.translate t) := by
  have hm : Measurable (fun C : Config => (C.translate t).countingMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simpa only [countingMeasure_apply _ hs, count_translate, id_eq] using
      (measurable_count (measurable_id.add_const t hs))
  intro s hs
  obtain ⟨v, hv, rfl⟩ := hs
  exact hm hv

def OnHalfLattice (C : Config) (θ : ℝ) : Prop :=
  ∀ x : ℝ, C.mult x ≠ 0 → ∃ j : ℤ, x = θ + (j : ℝ) / 2

def LatticeSupported (C : Config) : Prop := ∃ θ ∈ Ico 0 (1 / 2 : ℝ), C.OnHalfLattice θ

/-- The factorial test sums over injections of occurrence labels. -/
def factorialSum (C : Config) {n : ℕ} (F : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑' l : (Fin n ↪ C.Label), F (fun i => (l i).1)

/-- Each pair of labels is eligible, including identical labels. -/
def rawPairs (C : Config) (s : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' l : C.Label × C.Label,
    if l.1.1 ∈ Ico 0 1 ∧ l.2.1 - l.1.1 ∈ s then (1 : ℝ≥0∞) else 0

end Config

variable {Ω : Type*} [MeasurableSpace Ω]

def Stationary (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ t : ℝ, P.map (fun ω => (X ω).translate t) = P.map X

def UnitIntensity (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ a b : ℝ, a ≤ b → (∫ ω, (X ω).realCount (Ico a b) ∂P) = b - a

def LocalMoment (P : Measure Ω) (X : Ω → Config) (k : ℕ) : Prop :=
  ∀ a b : ℝ, Integrable (fun ω => ((X ω).realCount (Icc a b)) ^ k) P

abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- Lebesgue Fourier transform with the sign and 2π specified in Section 1. -/
def fourier {n : ℕ} (F : Coordinates n → ℂ) (ξ : Coordinates n) : ℂ :=
  ∫ x : Coordinates n, F x * Complex.exp
    (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)

def StrictTest {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) : Prop :=
  IsCompact (tsupport (fourier F)) ∧
    tsupport (fourier F) ⊆ {ξ | ∑ i, |ξ i| < 2}

def sineDensity {n : ℕ} (x : Coordinates n) : ℝ :=
  Matrix.det (fun i j : Fin n => Work2.sineKernel (x i - x j))

def Matches (P : Measure Ω) (X : Ω → Config) (n : ℕ) : Prop :=
  ∀ F : SchwartzMap (Coordinates n) ℂ, StrictTest F →
    (∫ ω, (X ω).factorialSum F ∂P) = ∫ x : Coordinates n, F x * (sineDensity x : ℂ)

def pairMeasure : Measure ℝ :=
  Measure.dirac 0 + Measure.sum (fun j : ℤ =>
    ENNReal.ofReal ((1 - (Work2.halfSine j)^2) / 2) • Measure.dirac ((j : ℝ) / 2))

/-- Borel-set equality records the entire reduced raw pair measure. -/
def PairConclusion (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → (∫⁻ ω, (X ω).rawPairs s ∂P) = pairMeasure s

/-- Target only: no proof or postulate of this proposition is introduced. -/
def TheoremOneTarget (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) : Prop :=
  Measurable X → Stationary P X → UnitIntensity P X → LocalMoment P X 4 →
  (∀ᵐ ω ∂P, (X ω).LatticeSupported) → Matches P X 2 → Matches P X 3 → Matches P X 4 →
  (∀ᵐ ω ∂P, (X ω).Simple) ∧ PairConclusion P X

end Work2.Model

#print axioms Work2.Model.Config.simple_iff_position_injective
#print axioms Work2.Model.Config.repeatedSiteTuples
#print axioms Work2.Model.Config.countingMeasure_apply
#print axioms Work2.Model.Config.count_singleton
#print axioms Work2.Model.Config.measurable_countingMeasure
#print axioms Work2.Model.Config.measurable_count
#print axioms Work2.Model.Config.measurable_realCount
#print axioms Work2.Model.Config.count_translate
#print axioms Work2.Model.Config.measurable_translate
