module

public import Mimics.CriticalFixed
public import Mimics.IndexWindows

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Work2 Work2.Cutoffs Work2.Model
variable {B : ℝ} {o : ℤ}

variable {P Q : Measure Counts} {J : Measure Joint} {ν : Measure ℝ}

theorem stationary_case (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B)
    (hj : JointLaw J) (hm : Mimic B (physical ha J)) (hs : Invariant (physical ha J)) :
    J = uniform.prod P :=
  stationary_unique hB (fixed_threshold ha hB hw hp he) hj hm hs

theorem independent_case (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) (hv : Phase ν)
    (hq : IsProbabilityMeasure Q) (hm : Mimic B (physical ha (ν.prod Q))) : Q = P :=
  fixed_threshold ha hB hw hp he Q (align_product hB hv hq hm)

theorem independent_options (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hv : Phase ν) :
    Mimic B (physical ha (ν.prod P)) ∧ (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform) :=
  phase_options ha hB hw hp hv

theorem endpoint_cases (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) : Conclusion ha B P :=
  ⟨fun θ _ _ => fixed_case ha hB hw hp he θ,
    fun _ => stationary_case ha hB hw hp he,
    fun _ hv _ => independent_case ha hB hw hp he hv,
    fun _ => independent_options ha hB hw hp⟩

theorem two_branches : TheoremC :=
  of_prop61 fun _ _ ha hB hw _ hp ht => proposition_6_1 ha hB hw hp ht

theorem no_multiple_site (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) (θ : ℝ)
    (hq : IsProbabilityMeasure Q) (hm : Mimic B (fixed ha θ Q)) : ∀ᵐ X ∂Q, ∀ i, X i ≤ 1 := by
  rw [fixed_case ha hB hw hp he θ hq hm]
  exact hp.2.1

end Mimics.Endpoint
