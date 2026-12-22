module

public import Mimics.UniformTail
public import Mimics.OddFrequency
public import Mimics.CoverMatch
public import Mimics.Principal
public import Mimics.GridMass
public import Mimics.ArcFourier

@[expose] public section
open MeasureTheory Set
namespace Mimics

def ReferenceProperties : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, ∀ Q, Sampled a Q →
    (∀ k, Q.map (shift k) = Q) ∧
    MixingInput Q (fun n : ℕ => translateIndices (n : ℤ)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℤ), Function.Injective s →
      ∀ T : Finset ι, 0 < Q.real {N | ∀ i, N (s i) = if i ∈ T then 1 else 0}) ∧
    (∀ i j : ℤ, Spectrum.basis.repr
      (Spectrum.projection a (Spectrum.basis j)) i = (Kernel a i j : ℂ))

theorem reference_properties : ReferenceProperties := by
  intro a ha Q hq
  exact ⟨Binary.reference_stationary hq,reference_mixing ha.1 hq,
    fun s hs => Binary.counts_full_support ha hq s hs,Spectrum.projection_kernel ha⟩

theorem section_two : ProjectionLawGoal.{0,0} ∧ ReferenceGoal ∧ ReferenceProperties ∧
    SamplingGoal ∧ Frequency.FrequencyGoal ∧ RhoOrderGoal ∧ StrictGoal ∧
    UniqueCrossingGoal ∧ UniformTailGoal ∧ ProjectionBoundGoal ∧ LocalBoundGoal ∧
    IndependentBoundGoal ∧ ConstantGoal :=
  ⟨projectionLaw, reference, reference_properties, sampling_match,
    Frequency.frequency,Parity.rate_order,strict_match,Parity.unique_crossing,lemma_2_2⟩

end Mimics
