module

public import Mimics.SlackWeights
public import Mimics.SlackEstimate

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ}

/-- Example 4.2. The bound holds for all matches while a strictly positive
match still exists. The spike may be centred at any odd site. -/
theorem example_4_2 (hM : 4 ∣ M) (i : Fin M) (hi : i.val % 2 = 1) :
    let ε := Real.exp (-(M:ℝ))
    let w := spike i ε
    let D := M / 4
    oddCount (evens M) = 0 ∧ 2*D + M/2 = M ∧
    OnComplement (evens M) w ∧ (∑ j, w j = 1) ∧ w i = 1-ε ∧
    (∃ v, (∀ j, 0 < v j) ∧ Match D w v) ∧
    ∀ v, (∀ j, 0 ≤ v j) → Match D w v →
      (∑ j ∈ evens M, v j) ≤ 2*ε/(1-cos (2*π/M)) ∧
      2*ε/(1-cos (2*π/M)) ≤ (M:ℝ)^2 * ε / 4 := by
  intro ε w D
  have hm : 4 ≤ M := by omega
  have hn : i ∉ evens M := by simp [even_mem,hi]
  have hp : 0 < ε := exp_pos _
  have hu : ε < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast (show 0 < M by omega)))
  have hc := spike_support hm hn hp hu
  have hsum : ∑ j, w j = 1 := spike_sum hm i ε
  have hall (j : Fin M) : 0 ≤ w j := by
    by_cases hj : j ∈ evens M
    · exact le_of_eq (hc.1 _ hj).symm
    · exact (hc.2 _ hj).le
  refine ⟨even_count M,by dsimp [D];omega,hc,hsum,spike_here i ε,?_,?_⟩
  · exact transfer (by omega) hc (by rw [even_count];dsimp [D];omega)
  · intro v hv h
    exact loss_transfer (by omega) (by dsimp [D];omega) hn hall hsum (spike_here i ε) hp.le hv h

end Mimics.Scalar
