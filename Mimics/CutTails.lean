module

public import Mimics.AbelInward
public import Mimics.CutIntervals

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {f : ℕ → ℝ} {s r D N : ℕ} {t : ℝ}
def WeightedTails (N D : ℕ) (C : ℝ) (f : ℕ → ℝ) :=
  ∀ t : ℝ, 1 ≤ t → t ≤ ↑(D-1:ℕ) →
    |weighted D ⌈t⌉₊ f| ≤ C * ell N t ^ (3/4:ℝ)
theorem root_budget (he : ell N s ≤ ell N t+1) {q : ℕ} (hq : q ≤ 1) :
    √(budget N s q) ≤ 4*√(√(ell N t)) := by
  have h1 := ell_one N t
  have h2 := one_le_sqrt.mpr h1
  have hp : 0 < 2+ell N s := by linarith [ell_one N s]
  have h3 : √(2+ell N s) ≤ 2*√(ell N t) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (ell_pos _ _).le]
    exact ⟨by positivity,by linarith⟩
  have h4 := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at h4
  have h5 : log ((q:ℝ)+1) ≤ 1 := (log_le_sub_one_of_pos (by positivity)).trans
    (by have : (q:ℝ) ≤ 1 := by exact_mod_cast hq
        linarith)
  rw [sqrt_le_iff,mul_pow,sq_sqrt (sqrt_nonneg _)]
  unfold budget
  exact ⟨by positivity,by linarith only [h2,h3,h4,h5]⟩
theorem three_fourths {x : ℝ} (hx : 0<x) : x^(3/4:ℝ) = √x * √(√x) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hx.le,← rpow_add hx]
  norm_num
theorem tail_factor (he : ell N s ≤ ell N t+1) :
    cutoff N s + 320*√(budget N s 1) ≤ 10000 * ell N t ^ (3/4:ℝ) := by
  have h1 := ell_one N t
  have h2 := one_le_sqrt.mpr h1
  have h3 : √(ell N s) ≤ 2*√(ell N t) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (ell_pos _ _).le]
    exact ⟨by positivity,by linarith⟩
  have h4 := mul_le_mul h3 (root_budget he (by decide : 0 ≤ 1)) (sqrt_nonneg _) (by positivity)
  have h5 := root_budget he (le_refl 1)
  rw [three_fourths (ell_pos N t)]
  unfold cutoff
  linarith only [h4,h5,mul_le_mul_of_nonneg_right h2 (sqrt_nonneg (√(ell N t))),
    sqrt_nonneg (√(ell N t))]
theorem all_tails (ha : Aligned N D f) (hw : Tails N D f) : WeightedTails N D 10000 f := by
  intro t ht hd
  have hr := Nat.le_ceil t
  have hr' : 0 < ⌈t⌉₊ := by exact_mod_cast (show (0:ℝ)< ⌈t⌉₊ by linarith)
  let i := Nat.log 2 ⌈t⌉₊
  let s := 2^i
  have hs : 0<s := by unfold s;positivity
  have hu : ⌈t⌉₊ ≤ 2*s := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌈t⌉₊
    rw [pow_succ'] at hh;exact hh.le
  have hc : t ≤ 2*s := hr.trans (by exact_mod_cast hu)
  exact (tail_between ha hw i (show s=2^i from rfl) (Nat.pow_log_le_self 2 hr'.ne') hu
    ((Nat.ceil_le.mpr hd).trans (Nat.sub_le _ _))).trans
    (tail_factor (ell_twice N (by positivity) (by linarith) hc))
def ErrorBounds (N D : ℕ) (C : ℝ) (e : ℕ → ℝ) :=
  ∀ b, Intervals N D C (face D b e) ∧ WeightedTails N D C (face D b e)
theorem simultaneous {α : Type} [Fintype α] {v : α → ℝ} {e : α → ℕ → ℝ}
    (h : Fluct N D v e) :
    Pr v (fun x => ¬ ErrorBounds N D 10000 (e x)) ≤ 1/16 := by
  refine le_trans (monoPr h.law ?_) (tested_good h)
  intro x hf ht
  exact hf (fun b => ⟨all_intervals (ht b).1,all_tails (ht b).1 (ht b).2⟩)

end Mimics.Cuts
