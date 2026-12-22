module
public import Mimics.Spacing12
public import Mimics.TheoremB
public import Mimics.TheoremC
public import Mimics.TheoremA

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Mimics.Cert

theorem at_one (ha : (0:ℝ) < 1/3) :
    ∃ P, Sampled (1/3) P ∧ (1:ℝ)/3*(1+1) < 1 ∧
      (∀ θ ∈ Ico (0:ℝ) 1, Mimic 1 (fixed ha θ P)) ∧
      ∃ Q, IsProbabilityMeasure Q ∧ ShiftErgodic Q ∧ (∀ᵐ N ∂Q, ∀ j, N j ≤ 2) ∧
        0 < contact Q ∧ (∀ θ ∈ Ico (0:ℝ) 1, Mimic 1 (fixed ha θ Q)) ∧
        (∀ ν, Phase ν → Mimic 1 (physical ha (ν.prod Q))) ∧
        FlowErgodic (physical ha (uniform.prod Q)) ∧ IntensityOne (physical ha (uniform.prod Q)) ∧
        OrderedRate (1/3) (uniform.prod Q) (contact Q / (1/3)) := by
  obtain ⟨P,hp⟩ := (reference (1/3) ⟨ha,by norm_num⟩).exists
  exact ⟨P,hp,theorem_B _ _ ha (by norm_num) (by norm_num) P hp (opposite hp).1⟩

theorem at_five_quarters (ha : (0:ℝ) < 1/3) :
    ∃ P, Sampled (1/3) P ∧
      (∀ θ ∈ Ico (0:ℝ) 1, ∀ Q, IsProbabilityMeasure Q → Mimic (5/4) (fixed ha θ Q) → Q = P) ∧
      (∀ J, JointLaw J → Mimic (5/4) (physical ha J) → Invariant (physical ha J) → J = uniform.prod P) ∧
      (∀ ν, Phase ν → ∀ Q, IsProbabilityMeasure Q → Mimic (5/4) (physical ha (ν.prod Q)) → Q = P) ∧
      (∀ ν, Phase ν → Mimic (5/4) (physical ha (ν.prod P)) ∧
        (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform)) := by
  obtain ⟨P,hp⟩ := (reference (1/3) ⟨ha,by norm_num⟩).exists
  exact ⟨P,hp,theorem_C _ _ ha (by norm_num) (by norm_num) P hp (opposite hp).2.le⟩

theorem open_region {a B : ℝ} (ha : 0 < a) :
    (1/2 < a ∧ max 0 (1/a-1) < B ∧ B < 1/(2*a)) ↔
    (0 < B ∧ B < 1 ∧ 1/(1+B) < a ∧ a < 1/(2*B)) := by
  rw [max_lt_iff,lt_div_iff₀ (by positivity : 0 < 2*a)]
  constructor
  · rintro ⟨hs,⟨hb,hl⟩,hu⟩
    rw [div_lt_iff₀ (by positivity : 0 < 1+B),lt_div_iff₀ (by positivity : 0 < 2*B)]
    have h := (div_lt_iff₀ ha).mp (show 1/a < B+1 by linarith)
    exact ⟨hb,by nlinarith,by nlinarith,by nlinarith⟩
  · rintro ⟨hb,hs,hl,hu⟩
    rw [div_lt_iff₀ (by positivity : 0 < 1+B)] at hl
    rw [lt_div_iff₀ (by positivity : 0 < 2*B)] at hu
    have h : 1/a < B+1 := (div_lt_iff₀ ha).mpr (by nlinarith)
    exact ⟨by nlinarith,⟨hb,by linarith⟩,by nlinarith⟩

theorem excluded (ha : (0:ℝ) < 4/5) :
    ¬ ∃ J, JointLaw J ∧ Mimic (2/5) (physical ha J) := by
  rw [((theorem_A (2/5) (by norm_num)).2.2 _ ha).1]
  norm_num

end Mimics.Cert

namespace Mimics

theorem classification : ClassificationGoal := ⟨reference,theorem_A,theorem_B,theorem_C⟩

end Mimics
