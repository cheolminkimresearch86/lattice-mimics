module

public import Mimics.CutGain
public import Mimics.OddIndicator

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Filter
variable {N n : ℕ} {ρ H c : ℝ} {X : Counts}
theorem cut_has_pair (hN : 0<N) (hn : N ≤ n) (hu : n ≤ 2*N)
    (hr : 0 < ρ) (hs : 20000 < ρ*√(N:ℝ))
    (h : Decomp N n H ρ c 10000 (oddStart n X)) :
    ∃ j, j < len n ∧ OddPair n X j := by
  obtain ⟨b,e,hb,he,hj⟩ := h
  by_contra! hz
  have low : (len n:ℝ)*ρ ≤ |mass e 0 (len n)| := by
    have ha : mass e 0 (len n) ≤ ∑ _ ∈ Ico 0 (0+len n), -ρ := by
      apply sum_le_sum
      intro j h
      have hl : j < len n := by simpa using (mem_Ico.mp h).2
      have hh := hj j hl
      rw [odd_indicator X hl,ind,ite_eq_right (hz j hl)] at hh
      linarith only [hh,(hb.1 j).1]
    simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.zero_add,Nat.sub_zero] at ha
    linarith only [ha,neg_le_abs (mass e 0 (len n))]
  have h1 := low.trans (whole_bound hN hn hu he)
  have h2 : 20000 < ρ*√(len n:ℝ) := hs.trans_le (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (by exact_mod_cast (show N ≤ len n by unfold len;omega))) hr.le)
  have h3 : 0 < √(len n:ℝ) := by
    have : 0 < len n := by unfold len;omega
    positivity
  have h4 := mul_lt_mul_of_pos_right h2 h3
  rw [mul_assoc,← sq,sq_sqrt (Nat.cast_nonneg _)] at h4
  linarith only [h1,h4]
theorem cut_has_site (X : Counts) {j : ℕ} (hj : j < len n) (h : OddPair n X j) :
    (window n X).Nonempty := by
  refine ⟨⟨j,hj⟩,?_⟩
  rw [← Scalar.hit_fin,window_hit X hj,decide_eq_true_eq]
  exact h.1
theorem eventually_pair (hr : 0 < ρ) : ∀ᶠ N : ℕ in atTop,
    ∀ n : ℕ, N ≤ n → n ≤ 2*N → ∀ H c X, Decomp N n H ρ c 10000 (oddStart n X) →
    ∃ j, j < len n ∧ OddPair n X j := by
  have ht : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop (20000/ρ))] with N hN hn
  rw [div_lt_iff₀ hr,mul_comm] at hn
  exact fun _ h1 h2 _ _ _ => cut_has_pair hN h1 h2 hr hn

end Mimics.Cuts
