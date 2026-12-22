module

public import Mimics.KObservable

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open scoped ContDiff
def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1 := by
  rw [step,div_le_iff₀ (by positivity)]
  simp

def outer {a b : ℝ} (h : a ≤ b) (n : ℕ) : ContDiffBump ((a+b)/2) where
  rIn := (b-a)/2 + step n
  rOut := (b-a)/2 + 2 * step n
  rIn_pos := by linarith [step_pos n]
  rIn_lt_rOut := by linarith [step_pos n]

def boxCut (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if h : a ≤ b then outer h n x else 0

theorem boxCut_smooth (a b : ℝ) (n : ℕ) : ContDiff ℝ ∞ (boxCut a b n) := by
  unfold boxCut
  by_cases h : a ≤ b
  · simp only [dite_eq_left h]
    exact (outer h n).contDiff
  · simp only [dite_eq_right h]
    exact contDiff_const

theorem boxCut_off {a b M x : ℝ} (ha : -M+2 ≤ a) (hb : b ≤ M-2)
    (hx : x ∉ Set.Icc (-M) M) (n : ℕ) : boxCut a b n x = 0 := by
  unfold boxCut
  split
  · apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    change (b-a)/2 + 2 * step n ≤ _
    rcases not_and_or.mp (show ¬ (-M ≤ x ∧ x ≤ M) from hx) with h|h
    · exact le_trans (by linarith [step_le n]) (neg_le_abs _)
    · exact le_trans (by linarith [step_le n]) (le_abs_self _)
  · rfl

theorem boxCut_at (a b x : ℝ) :
    ∀ᶠ n in atTop, boxCut a b n x = (Set.Icc a b).indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x ∈ Set.Icc a b
  · have h := hx.1.trans hx.2
    filter_upwards with n
    rw [Set.indicator_of_mem hx,boxCut,dite_eq_left h]
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change _ ≤ x - (a+b)/2 ∧ x - (a+b)/2 ≤ (b-a)/2 + step n
    simp only [outer]
    constructor <;> linarith [hx.1,hx.2,step_pos n]
  rw [Set.indicator_of_notMem hx]
  by_cases h : a ≤ b
  · have ht : Tendsto (fun n : ℕ => (b-a)/2 + 2 * step n) atTop (𝓝 ((b-a)/2)) := by
      simpa only [step,mul_zero,add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2 |>.const_add ((b-a)/2)
    have hi : (b-a)/2 < dist x ((a+b)/2) := by
      rw [Real.dist_eq]
      rcases not_and_or.mp (show ¬ (a ≤ x ∧ x ≤ b) from hx) with h'|h'
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    filter_upwards [ht.eventually (gt_mem_nhds hi)] with n hn
    rw [boxCut,dite_eq_left h]
    exact (outer h n).zero_of_le_dist (le_of_lt hn)
  · filter_upwards with n
    rw [boxCut,dite_eq_right h]

end Mimics.HalfTest
