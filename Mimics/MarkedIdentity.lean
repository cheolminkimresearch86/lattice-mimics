module

public import Mimics.MarkedProduct
public import Mimics.ExtractMark

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {T : Finset Slot} {χ : ℤ → ℝ}

open Work2.Model.Config
variable {N : Counts} {r : ℕ} {F U : ℤ → ℝ} {θ : ℝ}

theorem generating_same [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) (hq : Mimic B (fixed ha θ Q))
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (hu : ∀ i, 0 ≤ U i) (hf : BandSeq a θ B (fun i => χ i * U i)) (z : ℝ) :
    Same (retained P μ χ) (retained Q μ χ) (generating U z) := by
  have sp := per_disk hp hc hf hb hu z
  have sq := per_disk hq hc hf hb hu z
  have ep := generating_mean (means hB hp) hμ hc sp
  have eq := generating_mean (means hB hq) hμ hc sq
  have hz : BandSeq a θ B (fun i => χ i * (z * U i - 1)) := by
    convert (hf.scale z).sub hb using 1
    funext i;ring
  exact ⟨ep.1,eq.1,ep.2.trans ((mass_equal hp hq hz sp sq).trans eq.2.symm)⟩

theorem marked_same [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) (hq : Mimic B (fixed ha θ Q))
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (hu : ∀ i, 0 ≤ U i) (hf : BandSeq a θ B (fun i => χ i * U i)) (k : ℕ) :
    Same (retained P μ χ) (retained Q μ χ) (marked k U) := by
  refine extract (fun z _ => ?_) k
  rw [show slice 0 U z = generating U z by funext Y;simp [generating,slice]]
  exact generating_same hB hp hq hμ hc hb hu hf z

theorem lemma_6_2 [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) (hq : Mimic B (fixed ha θ Q))
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (hn : ∀ i, 0 ≤ F i) (hf : BandSeq a θ B F) (k : ℕ) :
    Same (retained P μ χ) (retained Q μ χ) (marked k (fun i => F i / χ i)) := by
  refine marked_same hB hp hq hμ hc hb (fun i => div_nonneg (hn i) (hc.pos i).le) ?_ k
  simpa only [mul_div_cancel₀ _ (hc.pos _).ne'] using hf

theorem score_transfer [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : 0 < B) (hp : Mimic B (fixed ha θ P)) (hq : Mimic B (fixed ha θ Q))
    (hμ : Fair μ) (hc : ProbCut χ) (hb : BandSeq a θ B χ)
    (hn : ∀ i, 0 ≤ U i) (hf : BandSeq a θ B (fun i => χ i * U i))
    {S : Finset ℤ} (hs : ∀ i ∈ S, 0 < U i) :
    Integrable (loss S U) (retained P μ χ) ∧
    (retained P μ χ).real {S.val} - errorMass (retained P μ χ) S U ≤
      (retained Q μ χ).real {S.val} := by
  have ht (j : ℤ) (_ : j ∈ S) : Same (retained P μ χ) (retained Q μ χ) (marked S.card (tilt j U)) := by
    apply marked_same hB hp hq hμ hc hb (fun i => mul_nonneg (hn i) (sq_nonneg _))
    convert hf.tilted ha j using 1
    funext i;unfold tilt;ring
  exact ⟨(same_loss ht).1,atom hn hs (marked_same hB hp hq hμ hc hb hn hf _) ht⟩

end Mimics.Pattern
