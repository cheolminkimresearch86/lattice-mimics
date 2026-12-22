module

public import Mimics.Targets

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern


def poly (E : Multiset ℤ) (x : ℝ) := (E.map (fun y : ℤ => x - (y:ℝ))).prod
def denom (D : Finset ℤ) (j : ℤ) := poly (D.erase j).val j
def res (D : Finset ℤ) (E : Multiset ℤ) (j : ℤ) := poly E j / denom D j
def cost (D : Finset ℤ) (E : Multiset ℤ) := ∑ j ∈ D, res D E j ^ 2

def SharpGoal : Prop :=
  ∀ (D : Finset ℤ) (E : Multiset ℤ), D.Nonempty → E.card = D.card →
    (∀ e ∈ E, e ∉ D) →
    (1:ℝ)/2 ≤ cost D E ∧
      (cost D E = 1/2 ↔ ∃ e : ℤ, D = {e-1,e+1} ∧ E = {e,e})

end Mimics.Pattern
