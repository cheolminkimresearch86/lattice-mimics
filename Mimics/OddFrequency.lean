module

public import Mimics.ThinOrder
public import Mimics.RateOrder

@[expose] public section
noncomputable section
namespace Mimics.Frequency
open MeasureTheory Filter Topology Mimics.Gaps Mimics.Parity Mimics.Binary
variable {P : Measure Counts}

open Mimics.Thin
variable {a p : ℝ} {U Q : Measure Ω}

theorem loss_bound (hu : DPP a U) (hq : Retained 1 p Q) :
    rho (U.map encode) - 2*(1-p)*a ≤ rho (((U.prod Q).map intersectBits).map encode) ∧
    rho (((U.prod Q).map intersectBits).map encode) ≤ rho (U.map encode) := by
  let _ := hu.1
  let _ := hq.1
  have g := of_bits hu.1 (stationary hu 1)
  have ht := independent_thinning hu hq
  have h := of_bits ht.1 (stationary_retained hu hq 1)
  have hw (n : ℕ) := ordered_bounds h g n (subword_mean (U := U) (Q := Q) n)
  have hd := (mean_rate g).sub (mean_rate h)
  constructor
  · apply sub_le_comm.mp
    apply le_of_tendsto hd
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← mul_sub,inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)]
    have hb := (hw n).2
    rw [retained_size ht,b_zero (encodes hu)] at hb
    linarith
  · apply sub_nonneg.mp
    apply ge_of_tendsto hd
    filter_upwards with n
    rw [← mul_sub]
    exact mul_nonneg (by positivity) (hw n).1

def maskLaw (P : Measure Counts) (Q : Measure Ω) : Measure Counts :=
  (((P.map decode).prod Q).map intersectBits).map encode

def FrequencyGoal : Prop :=
  ∀ a ∈ Set.Ioo (0:ℝ) 1, ∀ P, Sampled a P → ∀ p ∈ Set.Ioc (0:ℝ) 1,
  ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
    (∀ S E : Finset ℤ, Disjoint E S →
      Q.real (pattern id S E) = p^S.card * (1-p)^E.card) ∧
    IsProbabilityMeasure (maskLaw P Q) ∧
    (∀ (M L t : ℕ → ℕ), Scheme M L t a p →
      Tendsto (fun n => cyclic (M n) (L n) (t n) / M n) atTop (𝓝 (rho (maskLaw P Q)))) ∧
    rho P - 2*(1-p)*a ≤ rho (maskLaw P Q) ∧ rho (maskLaw P Q) ≤ rho P

theorem frequency : FrequencyGoal := by
  intro a _ P hp p hab
  obtain ⟨Q,hq⟩ := iid_exists hab.1 hab.2
  have hu := decodes hp
  have hr := of_bits (independent_thinning hu hq).1 (stationary_retained hu hq 1)
  refine ⟨Q,hq.1,iid_pattern hq,hr.pr,fun _ _ _ h => independent_limit h hu hq,?_⟩
  have ht := loss_bound hu hq
  rw [roundtrip hp] at ht
  exact ht

theorem lemma_2_1 : FrequencyGoal ∧ RhoOrderGoal ∧ StrictGoal :=
  ⟨frequency,Parity.rate_order,strict_match⟩

end Mimics.Frequency
