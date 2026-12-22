module

public import Mimics.EndpointCases

@[expose] public section
noncomputable section
namespace Mimics

/-- Paper I, Theorem C. The same endpoint test and common measure control every competitor. -/
theorem theorem_C : TheoremC :=
  fun _ _ ha hB hw _ hp he => Endpoint.endpoint_cases ha hB hw hp he

end Mimics
