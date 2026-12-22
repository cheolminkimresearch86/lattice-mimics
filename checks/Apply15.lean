import Mimics.Correspondence15
open Mimics MeasureTheory

/- Independent use of the public interfaces at the exact critical bandwidth.
   No hypothesis of a gap, no approximate numerical threshold. -/
theorem third_contrast (ha : (0:ℝ) < 1/3 := by norm_num) :
    ∃ P : Measure Counts, Sampled (1/3) P ∧
    ∃ B : ℝ, 1 < B ∧ B < 3/2 ∧ (1/3)*B = (1-rho P)/2 ∧
    (∀ θ ∈ Set.Ico (0:ℝ) 1, ∀ Q, IsProbabilityMeasure Q → Mimic B (fixed ha θ Q) → Q = P) ∧
    (∀ J, JointLaw J → Mimic B (physical ha J) → Invariant (physical ha J) → J = uniform.prod P) ∧
    (∀ ν, Phase ν → ∀ Q, IsProbabilityMeasure Q → Mimic B (physical ha (ν.prod Q)) → Q = P) ∧
    (∀ ν, Phase ν → Mimic B (physical ha (ν.prod P)) ∧
      (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform)) ∧
    (∃ J, JointLaw J ∧ J.map Prod.fst = uniform ∧ J.map Prod.snd ≠ P ∧
      (∀ᵐ p ∂J, ∀ j, p.2 j ≤ 1) ∧ Coupling.conditionalMeans (1/3) J ∧
      IntensityOne (physical ha J) ∧ Mimic B (physical ha J) ∧
      physical ha J ≠ physical ha (uniform.prod P) ∧
      (physical ha J).map (move (1/3)) ≠ physical ha J ∧
      ∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q) := by
  have h : (1:ℝ)/3 ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by norm_num⟩
  obtain ⟨P,hp,_⟩ := Mimics.reference (1/3) h
  have hl := Gaps.rho_pos h hp
  have hu := Gaps.rho_lt h hp
  let B := 3 * threshold P
  have hB : 1 < B := by unfold B threshold;linarith
  have hv : B < 3/2 := by unfold B threshold;linarith
  have hw : (1:ℝ)/3 * (1+B) ≤ 1 := by linarith
  have he : threshold P = (1:ℝ)/3 * B := by unfold B;ring
  obtain ⟨hf,hs,hi,ho⟩ := classification_101.2.2.2 _ _ ha (by linarith) hw P hp he.le
  obtain ⟨_,J,⟨hj,h1,h2,_,h3,h4,h5⟩,h6,h7,h8,h9⟩ :=
    Coupling.nonreference _ B ha (by linarith) hw P hp
  exact ⟨P,hp,B,hB,hv,he.symm,hf,hs,hi,ho,J,hj,h1,h9,h2,h3,h4,h5,h6,h7,h8⟩

#print axioms third_contrast
#check third_contrast (by norm_num)
