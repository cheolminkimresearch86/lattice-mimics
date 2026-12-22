module

public import Mimics.Targets

@[expose] public section
/-! Statement file for Paper I, §2.1. No L2 proof imports. -/
noncomputable section
open MeasureTheory Work2.Model Set
namespace Mimics

def ClosedBox {r : ℕ} (B : ℝ) (F : SchwartzMap (Coordinates r) ℂ) : Prop :=
  ∀ ξ ∈ tsupport (fourier F), ∀ i, |ξ i| ≤ B

def ClosedAtOrder (B : ℝ) (X : Measure Config) (r : ℕ) : Prop :=
  ∀ F : SchwartzMap (Coordinates r) ℂ, ClosedBox B F →
    (∀ᵐ C ∂X, Summable (fun l : Fin r ↪ C.Label => F (fun i => (l i).1))) ∧
    Integrable (fun C => C.factorialSum F) X ∧
    (∫ C, C.factorialSum F ∂X) = ∫ x : Coordinates r, F x * (sineDensity x : ℂ)

def Section21Goal : Prop :=
  (∀ (r : ℕ) (x : Coordinates r), 0 ≤ sineDensity x ∧ sineDensity x ≤ 1) ∧
  (∀ (r : ℕ) (F : SchwartzMap (Coordinates r) ℂ),
    Integrable (fun x => F x * (sineDensity x : ℂ))) ∧
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Measure Config, Mimic B X →
    (∀ᵐ C ∂X, ∀ (n : ℕ) (F : SchwartzMap (Coordinates n) ℂ),
      Summable (fun l : Fin n ↪ C.Label => ‖F (fun i => (l i).1)‖)) ∧
    ∀ r : ℕ, 0 < r →
      (∀ s t : ℝ, Integrable (fun C : Config => (C.realCount (Icc s t))^r) X) ∧
      (∀ s : ℝ,
        Integrable (fun C : Config =>
          ((⌊C.realCount (Icc s (s+1))⌋₊.descFactorial r : ℕ) : ℝ)) X ∧
        (∫ C, ((⌊C.realCount (Icc s (s+1))⌋₊.descFactorial r : ℕ) : ℝ) ∂X) ≤ K^r ∧
        (∫ C, (C.realCount (Icc s (s+1)))^r ∂X) ≤ (2*(r:ℝ))^r + 2^r*K^r) ∧
      ∀ F : SchwartzMap (Coordinates r) ℂ,
        Integrable (fun C : Config => ∑' l : Fin r ↪ C.Label, ‖F (fun i => (l i).1)‖) X ∧
        Integrable (fun C => C.factorialSum F) X

def BoundaryGoal : Prop :=
  ∀ B : ℝ, 0 < B → ∀ X : Measure Config, Mimic B X ↔
    IsProbabilityMeasure X ∧ ∀ r, 1 ≤ r → ClosedAtOrder B X r

end Mimics
