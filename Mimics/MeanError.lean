module

public import Mimics.StationaryBits

@[expose] public section
noncomputable section
namespace Mimics.Frequency
open MeasureTheory Filter Topology Mimics.Gaps Mimics.Parity Mimics.Binary
variable {P : Measure Counts}

open Finset

def gain (P : Measure Counts) (n : ℕ) :=
  ∑ d ∈ range n, Gaps.select (fun i => ¬Odd i) (Gaps.p P) d

theorem b_total (h : StationaryBits P) (n : ℕ) :
    ∑ k ∈ range n, b P k ≤ 1 := by
  simp_rw [Frequency.b_eq h]
  rw [sum_range_sub', Frequency.vac_zero h]
  exact sub_le_self _ measureReal_nonneg

theorem gap_sum (h : StationaryBits P) : HasSum (Gaps.p P) (b P 0) :=
  telescope (summable_of_sum_range_le (fun _ => measureReal_nonneg) (b_total h))
    (Frequency.p_eq h)

theorem gain_limit (h : StationaryBits P) :
    Tendsto (gain P) atTop (𝓝 (rho P)) := by
  have hs := (gap_sum h).summable
  have hg : Summable fun d => P.real (gap d) := (summable_nat_add_iff 1).mp hs
  have hr : rho P = ∑' d, Gaps.select (fun i => ¬Odd i) (Gaps.p P) d := odd_shift hg
  rw [hr]
  exact (select_sum _ hs).hasSum.tendsto_sum_nat

theorem gain_bounds (h : StationaryBits P) (n : ℕ) :
    gain P n ≤ rho P ∧ rho P ≤ gain P n + b P n := by
  have hi (k : ℕ) : gain P k ≤ gain P (k+1) ∧
      gain P (k+1) + b P (k+1) ≤ gain P k + b P k := by
    have h0 : 0 ≤ Gaps.p P k := measureReal_nonneg
    have he := Frequency.p_eq h k
    unfold gain
    rw [sum_range_succ]
    unfold Gaps.select
    split <;> constructor <;> linarith
  have ht := gain_limit h
  exact ⟨ge_of_tendsto ht ((eventually_ge_atTop n).mono fun k hk =>
    monotone_nat_of_le_succ (f := gain P) (fun i => (hi i).1) hk),
    le_of_tendsto ht ((eventually_ge_atTop n).mono fun k hk =>
      (le_add_of_nonneg_right (show 0 ≤ b P k from measureReal_nonneg)).trans
        (antitone_nat_of_succ_le (f := fun i => gain P i + b P i) (fun i => (hi i).2) hk))⟩

def mean (P : Measure Counts) (n : ℕ) := ∫ N, score n N ∂P

theorem mean_sum (h : StationaryBits P) (n : ℕ) :
    mean P n = ∑ i ∈ range n, gain P i := by
  have hm : ∀ i, gain P i = mean P (i+1) - mean P i :=
    fun i => (Frequency.mean_step h i).symm
  have h0 : mean P 0 = 0 := by simp [mean,score,configWord,word,line,steps_nil,edge]
  simp_rw [hm]
  rw [sum_range_sub,h0,sub_zero]

theorem mean_error (h : StationaryBits P) (n : ℕ) :
    mean P n ≤ n * rho P ∧ n * rho P ≤ mean P n + 1 := by
  have hc : ∑ _ ∈ range n, rho P = n * rho P := by simp
  rw [mean_sum h,← hc]
  refine ⟨sum_le_sum (fun i _ => (gain_bounds h i).1),?_⟩
  calc
    _ ≤ ∑ i ∈ range n, (gain P i + b P i) := sum_le_sum (fun i _ => (gain_bounds h i).2)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl (b_total h n)

theorem per_site (h : StationaryBits P) {n : ℕ} (hn : 0 < n) :
    mean P n / n ≤ rho P ∧ rho P ≤ mean P n / n + 1 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn',← add_div,le_div_iff₀ hn',mul_comm (rho P)]
  exact mean_error h n

end Mimics.Frequency
