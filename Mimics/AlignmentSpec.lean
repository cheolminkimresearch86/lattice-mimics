module

public import Mimics.Translations

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Set
namespace Mimics

/-! Frozen Paper I, Lemma 3.1, lines 757–873. Only L1/L2 definitions and
translations are imported. The physical phase is a times the first coordinate.
All shifts below act on the same joint sample. -/

def Through (B : ℝ) (X : Measure Config) (m : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ m → AtOrder B X n

def seriesAt {r : ℕ} (a : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (n : ℤ) (C : Config) :=
  C.factorialSum (fun x => F (fun i => x i - (n:ℝ)*a))

def observedError {a : ℝ} (ha : 0 < a) {r : ℕ} (F : SchwartzMap (Coordinates r) ℂ)
    (n : ℤ) (p : Joint) :=
  seriesAt a F n (grid ha p.1 p.2) - ∫ x, F x * (sineDensity x : ℂ)

def alignedError {a : ℝ} (ha : 0 < a) (J : Measure Joint) {r : ℕ}
    (F : SchwartzMap (Coordinates r) ℂ) (n : ℤ) :=
  (∫ p, seriesAt a F n (grid ha 0 p.2) ∂J) - ∫ x, F x * (sineDensity x : ℂ)

def ProductPhase (J : Measure Joint) : Prop :=
  J = (J.map Prod.fst).prod (J.map Prod.snd)

/-- The constant is uniform over all laws satisfying the indicated orders. -/
def BesselGoal : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, 0 < B → ∀ r : ℕ, 0 < r →
    ∀ F : SchwartzMap (Coordinates r) ℂ, Box B F →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J, JointLaw J → Through B (physical ha J) (2*r) →
      (∀ n, MemLp (observedError ha F n) 2 J) ∧
      ∀ H : Joint → ℂ, MemLp H 2 J →
        (∀ n, Integrable (fun p => H p * observedError ha F n p) J) ∧
        Summable (fun n => ‖∫ p, H p * observedError ha F n p ∂J‖^2) ∧
        (∑' n, ‖∫ p, H p * observedError ha F n p ∂J‖^2) ≤ C * ∫ p, ‖H p‖^2 ∂J

def AlignmentGoal : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, 0 < B → ∀ r : ℕ, 0 < r → ∀ J, JointLaw J →
    Through B (physical ha J) (2*r) →
    (∀ᵐ p ∂J, ∃ j, p.2 j ≠ 0) ∧
    (∀ F : SchwartzMap (Coordinates r) ℂ, Box B F →
      (∀ n, Integrable (fun p => seriesAt a F n (grid ha 0 p.2)) J) ∧
      Summable (fun n => ‖alignedError ha J F n‖^2)) ∧
    (Invariant (physical ha J) → J = uniform.prod (J.map Prod.snd)) ∧
    (Invariant (physical ha J) ∨ ProductPhase J →
      (∀ F : SchwartzMap (Coordinates r) ℂ, Box B F → ∀ n, alignedError ha J F n = 0) ∧
      AtOrder B (fixed ha 0 (J.map Prod.snd)) r)

end Mimics
