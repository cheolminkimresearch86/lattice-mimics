module

public import Mimics.GapSpec
public import Mimics.Crossing
public import Mimics.Attainment

@[expose] public section
open MeasureTheory Set
namespace Mimics

theorem sampling_match : SamplingGoal :=
  fun _ _ ha hw _ hp θ => sampled_mimic hp ha hw θ

theorem strict_match : StrictGoal := by
  intro a ha P hp
  obtain ⟨h1,h2⟩ := Gaps.strict ha hp
  exact ⟨h1,h2,Gaps.threshold_lt ha hp,Gaps.threshold_alternating ha hp⟩

theorem crossing_match : CrossingExistenceGoal := fun _ => Gaps.crossing_exists

theorem crossing_of_order (hm : RhoOrderGoal) : UniqueCrossingGoal := by
  intro B hB
  obtain ⟨a,ha,P,hp,he⟩ := crossing_match B hB
  have hu : 1/(1+B) < (1:ℝ) := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨a,⟨ha,P,hp,he⟩,?_⟩
  rintro b ⟨hb,Q,hq,hf⟩
  rcases lt_trichotomy b a with h|h|h
  · have hx := (hm b a hb.1 h.le (ha.2.trans hu) Q P hq hp).1
    nlinarith
  · exact h
  · have hx := (hm a b ha.1 h.le (hb.2.trans hu) P Q hp hq).1
    nlinarith

theorem theoremA_of_hole_bound
    (bound : ∀ B : ℝ, 0 < B → ∀ X, Mimic B X →
      ∀ u v, u < v → PrescribedHole X u v → v-u ≤ 1/(1+B))
    (necessity : ∀ a B : ℝ, ∀ ha : 0 < a, 0 < B →
      ∀ J, JointLaw J → Mimic B (physical ha J) → a*(1+B) ≤ 1) :
    TheoremA := by
  intro B hB
  refine ⟨bound B hB, attained_hole hB, ?_⟩
  intro a ha
  refine ⟨⟨?_,fun hw => (existence_direction ha hB hw).1⟩,
    fun hw => (existence_direction ha hB hw).2⟩
  rintro ⟨J,hj,h⟩
  exact necessity a B ha hB J hj h

end Mimics
