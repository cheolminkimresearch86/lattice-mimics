module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
/-! Specification, Paper I §2.2, lines 533–545. No import of the construction. -/
open Matrix Finset
open scoped Matrix
namespace Mimics
universe u v

def ProjectionLawGoal : Prop :=
  ∀ {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℂ), Vᴴ * V = 1 →
      ∃ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) ∧
        (∑ S : Finset ι, p S) = 1 ∧
        (∀ S : Finset ι, S.card ≠ Fintype.card κ → p S = 0) ∧
        (∀ (S : Finset ι) (e : S ≃ κ), p S = ‖(V.submatrix Subtype.val e).det‖ ^ 2) ∧
        ∀ I : Finset ι,
          ((∑ S : Finset ι with I ⊆ S, p S : ℝ) : ℂ) =
            ((V * Vᴴ).submatrix (fun i : I => i.val) Subtype.val).det

end Mimics
