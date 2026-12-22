module

public import Mimics.CriticalTests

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

theorem restrict_tests {X : Measure Config} {b : ℝ} (hb : b ≤ B) (h : Mimic B X) :
    Mimic b X :=
  ⟨h.1,fun r hr F hf => h.2 r hr F ⟨hf.1,fun ξ hξ i => (hf.2 ξ hξ i).trans_le hb⟩⟩

theorem at_equality (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P = a*B) :
    ∃ μ : Measure Counts, 0 < μ.real Set.univ ∧ μ ≤ P ∧ ∀ Q, FixedClass ha B Q → μ ≤ Q := by
  obtain ⟨μ,hμ,hd⟩ := common ha hB hw hp (proposition_6_1 ha hB hw hp he)
  exact ⟨μ,hμ,hd P ⟨hp.1,sampled_mimic hp ha hw 0⟩,hd⟩

theorem critical_zero (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P = a*B) : UniqueZero ha B P := by
  obtain ⟨μ,hμ,_,hd⟩ := at_equality ha hB hw hp he
  exact common_zero ha hw hp ⟨μ,hμ,hd⟩

theorem fixed_threshold (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) : UniqueZero ha B P := by
  have hu : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  let b := threshold P / a
  have hb : 0 < b := div_pos (by unfold threshold;linarith [Gaps.rho_lt hu hp,hu.2]) ha
  have hl : b ≤ B := (div_le_iff₀ ha).mpr (by linarith)
  have h0 := critical_zero ha hb (by nlinarith : a*(1+b) ≤ 1) hp
    (by unfold b;field_simp)
  exact fun Q hQ => h0 Q ⟨hQ.1,restrict_tests hl hQ.2⟩

theorem fixed_case (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) (θ : ℝ)
    (hq : IsProbabilityMeasure Q) (hm : Mimic B (fixed ha θ Q)) : Q = P :=
  fixed_threshold ha hB hw hp he Q ⟨hq,align_fixed hm⟩

end Mimics.Endpoint
