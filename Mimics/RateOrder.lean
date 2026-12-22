module

public import Mimics.ParityMean
public import Mimics.GapMatch

@[expose] public section
namespace Mimics.Parity
open Mimics.Gaps Mimics.Cover MeasureTheory Filter Topology
variable {a : ℝ} {P : Measure Counts}

variable {b : ℝ} {Q : Measure Counts}

theorem word_mean (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hp : Sampled a P) (hq : Sampled b Q) (n : ℕ) (F : List Bool → ℝ)
    (hf : ∀ l r, l.Sublist r → F l ≤ F r) :
    (∫ N, F (configWord N n) ∂P) ≤ ∫ N, F (configWord N n) ∂Q := by
  have h : Monotone (fun T => F (read n T)) := fun _ _ he => hf _ _ (read_mono he)
  have ht := average_mono ha hab hb hp hq (sites n) h
  simp_rw [read_eq] at ht
  exact ht

theorem mean_sandwich (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hp : Sampled a P) (hq : Sampled b Q) (n : ℕ) :
    0 ≤ (∫ N, score n N ∂Q) - (∫ N, score n N ∂P) ∧
    (∫ N, score n N ∂Q) - (∫ N, score n N ∂P) ≤ 2*n*(b-a) := by
  let _ := hp.1
  let _ := hq.1
  constructor
  · apply sub_nonneg.mpr
    exact word_mean ha hab hb hp hq n (fun l => line l)
      (fun _ _ h => by exact_mod_cast (sublist_line h).1)
  have hu (l r : List Bool) (h : l.Sublist r) :
      (2:ℝ)*l.length - line l ≤ 2*r.length - line r := by
    have ht : line r + 2*l.length ≤ 2*r.length + line l := by
      have := (sublist_line h).2
      have := h.length_le
      omega
    have hh : (line r:ℝ) + 2*l.length ≤ 2*r.length + line l := by exact_mod_cast ht
    linarith
  have he := word_mean ha hab hb hp hq n (fun l => (2:ℝ)*l.length-line l) hu
  change (∫ N, (2:ℝ) * size n N - score n N ∂P) ≤ ∫ N, (2:ℝ)*size n N - score n N ∂Q at he
  have hs (R : Measure Counts) [IsProbabilityMeasure R] : Integrable (score n) R :=
    obs_int (fun l => line l) n
  have ht (R : Measure Counts) [IsProbabilityMeasure R] : Integrable (size n) R :=
    obs_int (fun l => l.length) n
  rw [integral_sub ((ht P).const_mul _) (hs P),integral_sub ((ht Q).const_mul _) (hs Q),
    integral_const_mul,integral_const_mul,mean_size hp,mean_size hq] at he
  linarith

theorem rate_order : RhoOrderGoal := by
  intro a b ha hab hb P Q hp hq
  have hd := (mean_limit ⟨ha.trans_le hab,hb⟩ hq).sub (mean_limit ⟨ha,hab.trans_lt hb⟩ hp)
  constructor
  · refine ge_of_tendsto hd ?_
    filter_upwards with n
    rw [← mul_sub]
    exact mul_nonneg (by positivity) (mean_sandwich ha hab hb hp hq n).1
  · refine le_of_tendsto hd ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← mul_sub,inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith [(mean_sandwich ha hab hb hp hq n).2]

theorem unique_crossing : UniqueCrossingGoal := crossing_of_order rate_order

end Mimics.Parity
