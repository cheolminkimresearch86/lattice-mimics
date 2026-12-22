module

public import Mimics.GridOptions
public import Mimics.PhaseIntensity

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}

def Conclusion (ha : 0 < a) (B : ℝ) (P : Measure Counts) : Prop :=
  (∀ θ ∈ Set.Ico (0:ℝ) 1, ∀ Q, IsProbabilityMeasure Q → Mimic B (fixed ha θ Q) → Q = P) ∧
  (∀ J, JointLaw J → Mimic B (physical ha J) → Invariant (physical ha J) → J = uniform.prod P) ∧
  (∀ ν, Phase ν → ∀ Q, IsProbabilityMeasure Q → Mimic B (physical ha (ν.prod Q)) → Q = P) ∧
  (∀ ν, Phase ν → Mimic B (physical ha (ν.prod P)) ∧
    (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform))

theorem cases_iff (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1) (hp : Sampled a P) :
    Conclusion ha B P ↔ UniqueZero ha B P := by
  refine ⟨fun h Q hq => h.1 0 ⟨le_rfl,zero_lt_one⟩ Q hq.1 hq.2,fun h => ?_⟩
  exact ⟨fun _ _ Q hq hm => h Q ⟨hq,align_fixed hm⟩,fun _ => stationary_unique hB h,
    fun _ hv Q hq hm => h Q (align_product hB hv hq hm),fun _ => phase_options ha hB hw hp⟩

theorem strict_cases (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hs : threshold P < a*B) : Conclusion ha B P :=
  (cases_iff ha hB hw hp).mpr (strict_zero ha hB hw hp hs)

theorem reduce_equality :
    TheoremC ↔ ∀ a B : ℝ, ∀ ha : 0 < a, 0 < B → a*(1+B) ≤ 1 →
      ∀ P, Sampled a P → threshold P = a*B → UniqueZero ha B P := by
  constructor
  · intro h x y hx hy hw R hr he
    exact (cases_iff hx hy hw hr).mp (h x y hx hy hw R hr he.le)
  · intro h x y hx hy hw R hr he
    rcases he.eq_or_lt with e|e
    · exact (cases_iff hx hy hw hr).mpr (h x y hx hy hw R hr e)
    · exact strict_cases hx hy hw hr e

end Mimics.Endpoint
