module
public import Revision.Maximal
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset
namespace Mimics.Spatial
set_option maxHeartbeats 1100000
variable {Q : Measure Counts} {f : Counts → ℝ}

def avg (f : Counts → ℝ) (x : Counts) (n : ℕ) :=
  (∑ j ∈ range n, f (shift j x)) / (n:ℝ)

theorem sum_peak (f : Counts → ℝ) (x : Counts) (n : ℕ) :
    ∑ j ∈ range n, f (shift j x) ≤ peak f n x := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    rw [sum_range_succ',peak_succ]
    have e (j : ℕ) : shift (↑(j+1:ℕ)) x = shift j (shift 1 x) := by
      funext i; unfold shift;congr 1;omega
    simp_rw [e]
    rw [Nat.cast_zero,show shift 0 x = x by funext i;simp [shift],add_comm]
    exact (add_le_add le_rfl (ih _)).trans (le_max_right _ _)

variable [IsProbabilityMeasure Q]

theorem eventual_upper (hq : ShiftErgodic Q) (hm : Measurable f) (hi : Integrable f Q) :
    ∀ᵐ x ∂Q, ∀ c : ℝ, (∫ y, f y ∂Q) < c → ∀ᶠ n in atTop, avg f x n < c := by
  let u := ∫ y, f y ∂Q
  let b (k : ℕ) := u + 1/((k:ℝ)+1)
  have h (k : ℕ) : ∀ᵐ x ∂Q, x ∈ bounded (fun y => f y - b k) := by
    apply bounded_ae hq (hm.sub measurable_const) (hi.sub (integrable_const _))
    simp only [Pi.sub_apply]
    rw [integral_sub hi (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    change u-(u+1/((k:ℝ)+1)) < 0
    linarith [show (0:ℝ) < 1/((k:ℝ)+1) by positivity]
  filter_upwards [ae_all_iff.mpr h] with x hx c hc
  have hb : Tendsto b atTop (𝓝 u) := by
    simpa only [add_zero] using tendsto_const_nhds (x:=u) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  obtain ⟨k,hk⟩ := (hb.eventually (gt_mem_nhds hc)).exists
  obtain ⟨A,hA⟩ := hx k
  have ht : Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hk)),eventually_gt_atTop 0] with n hn hn'
  have hlim := (sum_peak _ x n).trans (hA n)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hlim
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  change A / (n:ℝ) < c-b k at hn
  rw [div_lt_iff₀ hn0] at hn
  rw [avg,div_lt_iff₀ hn0]
  linarith

theorem shift_mean (hq : ShiftErgodic Q) (hm : Measurable f) (hi : Integrable f Q) :
    ∀ᵐ x ∂Q, Tendsto (avg f x) atTop (𝓝 (∫ y, f y ∂Q)) := by
  filter_upwards [eventual_upper hq hm hi,eventual_upper hq hm.neg hi.neg] with x hu hl
  refine tendsto_order.mpr ⟨?_,hu⟩
  intro c hc
  have ht := hl (-c) (by simp only [Pi.neg_apply,integral_neg]; linarith)
  filter_upwards [ht] with n hn
  simpa [avg,sum_neg_distrib,neg_div] using hn

def atSite (x : Counts) : ℝ := (x 0).descFactorial 2

theorem spatial_contact (hq : ShiftErgodic Q) (hcap : ∀ᵐ x ∂Q, ∀ j, x j ≤ 2) :
    ∀ᵐ x ∂Q, Tendsto (fun n : ℕ =>
      (∑ j ∈ range n, ((x j).descFactorial 2:ℝ)) / (n:ℝ)) atTop (𝓝 (contact Q)) := by
  have hm : Measurable atSite :=
    (measurable_of_countable (fun k : ℕ => (k.descFactorial 2:ℝ))).comp (measurable_pi_apply 0)
  have hi : Integrable atSite Q := by
    apply (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hcap] with x hx
    have := hx 0
    unfold atSite
    interval_cases h : x 0 <;> norm_num [Nat.descFactorial]
  filter_upwards [shift_mean hq hm hi] with x hx
  change Tendsto (fun n : ℕ => (∑ j ∈ range n, atSite (shift j x)) / (n:ℝ)) atTop _ at hx
  simpa only [atSite,shift,zero_add,contact] using hx
end Mimics.Spatial

namespace Mimics.Quad
open Spatial
theorem ergodic_positive_spatial {a B : ℝ} {P : Measure Counts}
    (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ Q : Measure Counts, IsProbabilityMeasure Q ∧ ShiftErgodic Q ∧
      (∀ᵐ x ∂Q, ∀ j, x j ≤ 2) ∧ (∫ x, (x 0:ℝ) ∂Q) = a ∧ 0 < contact Q ∧
      (∀ θ : ℝ, Mimic B (fixed ha θ Q)) ∧
      ∀ᵐ x ∂Q, Tendsto (fun n : ℕ =>
        (∑ j ∈ range n, ((x j).descFactorial 2:ℝ)) / (n:ℝ)) atTop (𝓝 (contact Q)) := by
  obtain ⟨Q,hQ,he,hc,hm,hp',hf⟩ := ergodic_positive_projection ha ha' hB hp h
  exact ⟨Q,hQ,he,hc,hm,hp',hf,spatial_contact he hc⟩
end Mimics.Quad
