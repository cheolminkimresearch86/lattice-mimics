module

public import Mimics.Targets

@[expose] public section
/-! Statements independent of the construction. The two remaining directions
in Theorem A and the uniqueness of the crossing are separate obligations. -/
open MeasureTheory Set
namespace Mimics

def SamplingGoal : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, a * (1+B) ≤ 1 →
  ∀ P, Sampled a P → ∀ θ : ℝ, Mimic B (fixed ha θ P)

def StrictGoal : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, ∀ P, Sampled a P →
  max 0 (2*a - 1) < rho P ∧ rho P < a ∧ threshold P < 1-a ∧
  threshold P = ∑' n : ℕ, (-1:ℝ)^n *
    P.real {N | ∀ j : ℤ, 0 ≤ j → j < ↑(n+1 : ℕ) → N j = 0}

def CrossingExistenceGoal : Prop :=
  ∀ B : ℝ, 0 < B → ∃ a ∈ Ioo (0:ℝ) (1/(1+B)), ∃ P,
    Sampled a P ∧ 2*B*a + rho P = 1

def RhoOrderGoal : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∀ P Q,
   Sampled a P → Sampled b Q → 0 ≤ rho Q - rho P ∧ rho Q - rho P ≤ 2*(b-a)

def UniqueCrossingGoal : Prop :=
  ∀ B : ℝ, 0 < B → ∃! a, a ∈ Ioo (0:ℝ) (1/(1+B)) ∧
    ∃ P, Sampled a P ∧ 2*B*a + rho P = 1

end Mimics
