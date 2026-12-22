module

public import Mimics.PathMean

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {μ ν κ : ProbabilityMeasure Path3} {S T : Set (ProbabilityMeasure Path3)}
variable {E : Set Path3} {ha : 0 < a}

theorem ergodic_positive {P : Measure Counts} (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ Q : Measure Counts, IsProbabilityMeasure Q ∧ ShiftErgodic Q ∧
      (∀ᵐ N ∂Q, ∀ j, N j ≤ 2) ∧ (∫ N, (N 0:ℝ) ∂Q) = a ∧ 0 < contact Q ∧
      ∀ θ : ℝ, Mimic B (fixed ha θ Q) := by
  obtain ⟨ν,hν,_⟩ := stable_positive ha ha' hB hp h
  obtain ⟨μ,hμ,hh,_⟩ := pool_max ha ha' hB hp h
  have he := mean_unique hB hμ.1 (ν:=ν) ⟨hν.1,hν.2.2⟩
  exact ⟨asCounts μ,counts_prob _,counts_ergodic hB hμ,counts_bound _,
    (counts_moment μ Nat.cast).trans (he.trans hν.2.1),
    hh.trans_eq (counts_moment μ fall2).symm,path_mimic ha hμ.1.2⟩

end Mimics.Quad
