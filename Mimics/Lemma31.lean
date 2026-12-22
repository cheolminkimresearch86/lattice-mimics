module

public import Mimics.AlignmentBridge

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Set
namespace Mimics

/-! Paper I v1.0.0, Lemma 3.1. Both assertions use the open test box of L1.
The product assumption is invoked only after square summability. -/
open Alignment

theorem alignment_goal : AlignmentGoal := by
  intro a B ha hB r hr J hj h
  let _ := hj.1
  obtain ⟨d,d₁⟩ := frames hB hr h
  refine ⟨occupied d₁,?_,stationary_phase d₁ hj.2,?_⟩
  · intro F hf
    obtain ⟨_,g,_⟩ := envelope_exists hB 1
    constructor
    · intro n
      simp_rw [seriesAt_eq]
      exact base_int d hj.2 F _
    · simp_rw [aligned_eq]
      exact (aligned_squares d hj.2 g hf 0).1
  · rintro (hs|hp)
    · refine ⟨?_,stationary_order d d₁ hj.2 hs⟩
      intro F hf n
      rw [aligned_eq]
      exact stationary_zero d d₁ hj.2 hs hf _
    · obtain ⟨hz,ho⟩ := product_conclusion hj d hp
      refine ⟨?_,ho⟩
      intro F hf n
      rw [aligned_eq]
      exact hz F hf _

theorem lemma_3_1 : BesselGoal ∧ AlignmentGoal := ⟨bessel_goal,alignment_goal⟩

end Mimics
