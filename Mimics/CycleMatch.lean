module

public import Mimics.CycleSpec
public import Mimics.Projection

@[expose] public section
namespace Mimics
open FiniteLaw

theorem projectionLaw : ProjectionLawGoal := by
  intro ι κ _ _ _ _ V hv
  refine ⟨weight V, weight_nonneg V, weight_sum V hv, ?_, weight_order V hv, weight_inclusion V hv⟩
  intro S h
  simp [weight, h]

end Mimics
