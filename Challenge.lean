module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Theorem A (existence and holes), Theorem B (positive contact), and Theorem C
(uniqueness including equality), Cheolmin Kim, DOI 10.5281/zenodo.25509355.
Only the final statement is a Comparator question. Solution imports the proofs.
All phase coordinates are fractions of the lattice spacing. -/
@[expose] public section
noncomputable section
namespace Work2

/-- Normalized sinc with continuous value one at zero. -/
noncomputable def sineKernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)
end Work2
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

/-- Evaluation of a configuration on a spatial set, with multiplicities. -/
def count (C : Config) (s : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' x : ℝ, if x ∈ s then (C.mult x : ℝ≥0∞) else 0

/-- Atomic measure weighted by the local multiplicities. -/
def countingMeasure (C : Config) : Measure ℝ :=
  Measure.sum (fun x : ℝ => (C.mult x : ℝ≥0∞) • Measure.dirac x)

/-- The ordinary evaluation sigma-algebra of counting measures. -/
instance : MeasurableSpace Config :=
  (inferInstance : MeasurableSpace (Measure ℝ)).comap countingMeasure

/-- Positive translation sends an occurrence at x to one at x+t. -/
def translate (C : Config) (t : ℝ) : Config where
  mult x := C.mult (x - t)
  locallyFinite a b := by
    apply ((C.locallyFinite (a - t) (b - t)).image (fun x : ℝ => x + t)).subset
    rintro x ⟨⟨ha, hb⟩, hpos⟩
    exact ⟨x - t, ⟨⟨sub_le_sub_right ha t, sub_le_sub_right hb t⟩, hpos⟩, sub_add_cancel _ _⟩

/-- The factorial test sums over injections of occurrence labels. -/
def factorialSum (C : Config) {n : ℕ} (F : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑' l : (Fin n ↪ C.Label), F (fun i => (l i).1)

end Config

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every real translation preserves the configuration law. -/
def Stationary (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ t : ℝ, P.map (fun ω => (X ω).translate t) = P.map X

/-- Ordered real coordinates of a tuple of length n. -/
abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- The numeral 2 is at least two. This reproduces the proof term and name
generated in the corresponding source module before the modules were combined. -/
theorem _root_.Work2.Model.Config.OnHalfLattice._proof_1 : (1 + 1 : ℕ).AtLeastTwo :=
  Nat.instAtLeastTwoHAddOfNat 1

/-- Lebesgue Fourier transform with the sign and 2π specified in Section 1. -/
def fourier {n : ℕ} (F : Coordinates n → ℂ) (ξ : Coordinates n) : ℂ :=
  ∫ x : Coordinates n, F x * Complex.exp
    (((-(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Work2.Model.Config.OnHalfLattice._proof_1)) * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)

/-- Determinant giving the sine process factorial density. -/
def sineDensity {n : ℕ} (x : Coordinates n) : ℝ :=
  Matrix.det (fun i j : Fin n => Work2.sineKernel (x i - x j))

end Work2.Model
open MeasureTheory Set Work2.Model
open Work2.Model.Config
open scoped ENNReal BigOperators
namespace Mimics

/-- Nonnegative integer occupancies indexed by lattice sites. -/
abbrev Counts := ℤ → ℕ

/-- Physical position at spacing a and normalized offset θ. -/
def site (a θ : ℝ) (j : ℤ) : ℝ := a * ((j : ℝ) + θ)

variable {a : ℝ}
/-- Configuration with the prescribed multiplicities on the grid and zero elsewhere. -/
def grid (ha : 0 < a) (θ : ℝ) (N : Counts) : Config where
  mult := Function.extend (site a θ) N (fun _ => 0)
  locallyFinite l r := by
    apply ((Set.finite_Icc (⌊l/a-θ⌋ : ℤ) ⌈r/a-θ⌉).image (site a θ)).subset
    rintro x ⟨hx, hne⟩
    have hex : ∃ j, site a θ j = x := by
      by_contra h
      exact hne (Function.extend_apply' N _ _ h)
    obtain ⟨j, rfl⟩ := hex
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · apply Int.floor_le_iff.mpr
      have h : l/a ≤ j + θ := (div_le_iff₀' ha).mpr hx.1
      linarith
    · apply Int.le_ceil_iff.mpr
      have h : (j:ℝ) + θ ≤ r/a := (le_div_iff₀' ha).mpr hx.2
      linarith

/-- Compact Fourier support inside the open coordinate box of radius B. -/
def Box {r : ℕ} (B : ℝ) (F : SchwartzMap (Coordinates r) ℂ) : Prop :=
  IsCompact (tsupport (fourier F)) ∧ ∀ ξ ∈ tsupport (fourier F), ∀ i, |ξ i| < B

/-- Ordinary sums and expectations. In particular Lean's default value
of a divergent series or a nonintegrable integral cannot certify a match. -/
def AtOrder (B : ℝ) (X : Measure Config) (r : ℕ) : Prop :=
  ∀ F : SchwartzMap (Coordinates r) ℂ, Box B F →
    (∀ᵐ C ∂X, Summable (fun l : Fin r ↪ C.Label => F (fun i => (l i).1))) ∧
    Integrable (fun C => C.factorialSum F) X ∧
    (∫ C, C.factorialSum F ∂X) = ∫ x : Coordinates r, F x * (sineDensity x : ℂ)

/-- Probability law matching every positive factorial order in the box. -/
def Mimic (B : ℝ) (X : Measure Config) : Prop :=
  IsProbabilityMeasure X ∧ ∀ r, 1 ≤ r → AtOrder B X r

/-- Normalized offset paired with a sequence of counts. -/
abbrev Joint := ℝ × Counts
/-- Offset law supported on the half-open unit interval. -/
def Phase (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ᵐ θ ∂ν, θ ∈ Ico (0:ℝ) 1
/-- Joint probability with normalized offset, allowing arbitrary dependence. -/
def JointLaw (J : Measure Joint) : Prop :=
  IsProbabilityMeasure J ∧ ∀ᵐ p ∂J, p.1 ∈ Ico (0:ℝ) 1
/-- Uniform offset distribution on the half-open unit interval. -/
def uniform : Measure ℝ := volume.restrict (Ico 0 1)
/-- Pushforward of the joint law to configurations. -/
def physical {a : ℝ} (ha : 0 < a) (J : Measure Joint) : Measure Config :=
  J.map (fun p => grid ha p.1 p.2)
/-- Configuration law for a deterministic offset. -/
def fixed {a : ℝ} (ha : 0 < a) (θ : ℝ) (Q : Measure Counts) : Measure Config :=
  Q.map (grid ha θ)
/-- Translation invariance in physical space. -/
def Invariant (X : Measure Config) : Prop := Stationary X id
/-- Expected counting measure equals Lebesgue measure. -/
def IntensityOne (X : Measure Config) : Prop := X.bind Config.countingMeasure = volume
/-- Discrete sine kernel sampled at spacing a with normalization a. -/
def Kernel (a : ℝ) (i j : ℤ) : ℝ := a * Work2.sineKernel (a * ((i : ℝ) - j))
/-- Simple count law determined by finite inclusion determinants. -/
def Sampled (a : ℝ) (P : Measure Counts) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ N ∂P, ∀ j, N j ≤ 1) ∧
  ∀ I : Finset ℤ, P.real {N | ∀ j ∈ I, N j = 1} =
    Matrix.det (fun i j : I => Kernel a i.val j.val)

/-- Probability per site of an occupied origin followed by an odd gap to the next particle. -/
def rho (P : Measure Counts) : ℝ :=
  ∑' d : ℕ, if Odd d then
    P.real {N | N 0 = 1 ∧ N (d : ℤ) = 1 ∧ ∀ j : ℤ, 0 < j → j < d → N j = 0} else 0

/-- The numeral 2 is at least two. This reproduces the proof term and name
generated in the corresponding source module before the modules were combined. -/
theorem _root_.Mimics.threshold._proof_1 : (1 + 1 : ℕ).AtLeastTwo :=
  Nat.instAtLeastTwoHAddOfNat 1

/-- Critical value of aB for the sampled law. -/
def threshold (P : Measure Counts) : ℝ := (1 - rho P) / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast Mimics.threshold._proof_1))
/-- Mean number of ordered pairs of distinct occurrences at site zero. -/
def contact (P : Measure Counts) : ℝ :=
  ∫ N, ((N 0).descFactorial 2 : ℝ) ∂P

/-- Relabel sites by an integer displacement. -/
def shift (k : ℤ) (N : Counts) : Counts := fun j => N (j+k)
/-- Invariance and triviality of events invariant modulo null sets under all integer shifts. -/
def ShiftErgodic (Q : Measure Counts) : Prop :=
  (∀ k, Q.map (shift k) = Q) ∧
  ∀ E : Set Counts, MeasurableSet E → (∀ k, shift k ⁻¹' E =ᵐ[Q] E) → Q E = 0 ∨ Q E = 1

/-- Physical stationarity and triviality of translation-invariant events modulo null sets. -/
def FlowErgodic (X : Measure Config) : Prop :=
  Invariant X ∧ ∀ E : Set Config, MeasurableSet E →
    (∀ t : ℝ, (fun C : Config => C.translate t) ⁻¹' E =ᵐ[X] E) → X E = 0 ∨ X E = 1

/-- The expected measure of ordered co-located pairs has density c. -/
def OrderedRate (a : ℝ) (J : Measure Joint) (c : ℝ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    (∫⁻ p, ∑' j : ℤ, s.indicator (fun _ => ((p.2 j).descFactorial 2 : ℝ≥0∞))
      (site a p.1 j) ∂J) = ENNReal.ofReal c * volume s

/-- A fixed open interval is empty almost surely. -/
def PrescribedHole (X : Measure Config) (u v : ℝ) : Prop :=
  ∀ᵐ C ∂X, C.count (Ioo u v) = 0

/-- The sampled law exists uniquely at every spacing strictly between zero and one. -/
def ReferenceGoal : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → ∃! P, Sampled a P

/-- Sharp prescribed hole bound and exact common-grid existence criterion. -/
def TheoremA : Prop :=
  ∀ B : ℝ, 0 < B →
    (∀ X, Mimic B X → ∀ u v, u < v → PrescribedHole X u v → v-u ≤ 1/(1+B)) ∧
    (∃ X, Mimic B X ∧ PrescribedHole X 0 (1/(1+B))) ∧
    (∀ a : ℝ, ∀ ha : 0 < a,
      ((∃ J, JointLaw J ∧ Mimic B (physical ha J)) ↔ a*(1+B) ≤ 1) ∧
      (a*(1+B) ≤ 1 → ∀ θ ∈ Ico (0:ℝ) 1, ∃ Q, IsProbabilityMeasure Q ∧ Mimic B (fixed ha θ Q)))

/-- Below threshold a bounded ergodic mimic has positive contact. -/
def TheoremB : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, a < 1 → 0 < B →
  ∀ P, Sampled a P → a*B < threshold P →
    a*(1+B) < 1 ∧ (∀ θ ∈ Ico (0:ℝ) 1, Mimic B (fixed ha θ P)) ∧
    ∃ Q, IsProbabilityMeasure Q ∧ ShiftErgodic Q ∧ (∀ᵐ N ∂Q, ∀ j, N j ≤ 2) ∧
      0 < contact Q ∧ (∀ θ ∈ Ico (0:ℝ) 1, Mimic B (fixed ha θ Q)) ∧
      (∀ ν, Phase ν → Mimic B (physical ha (ν.prod Q))) ∧
      FlowErgodic (physical ha (uniform.prod Q)) ∧ IntensityOne (physical ha (uniform.prod Q)) ∧
      OrderedRate a (uniform.prod Q) (contact Q / a)

/-- At and above threshold the reference law is forced in three regimes only. -/
def TheoremC : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, 0 < B → a*(1+B) ≤ 1 →
  ∀ P, Sampled a P → threshold P ≤ a*B →
    (∀ θ ∈ Ico (0:ℝ) 1, ∀ Q, IsProbabilityMeasure Q → Mimic B (fixed ha θ Q) → Q = P) ∧
    (∀ J, JointLaw J → Mimic B (physical ha J) → Invariant (physical ha J) → J = uniform.prod P) ∧
    (∀ ν, Phase ν → ∀ Q, IsProbabilityMeasure Q → Mimic B (physical ha (ν.prod Q)) → Q = P) ∧
    (∀ ν, Phase ν → Mimic B (physical ha (ν.prod P)) ∧
      (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform))

/-- Package the existence of the reference with the two uses of its value. -/
def ClassificationGoal : Prop := ReferenceGoal ∧ TheoremA ∧ TheoremB ∧ TheoremC

end Mimics

/-- The unique reference law, the sharp existence and hole bounds, positive
contact below threshold, and uniqueness in the three stated regimes. -/
theorem Mimics.lattice_classification : Mimics.ClassificationGoal := by sorry
