module

public import Mimics.ScaleAbsorb

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem log_quarter (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A * log N ≤ √(√(N:ℝ)) := by
  have ht : Tendsto (fun N : ℕ => √(√(√(N:ℝ)))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [ht.eventually (eventually_ge_atTop (8*|A|)),eventually_ge_atTop 1] with N h hn
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h0 := zero_lt_one.trans_le hh
  have he := Real.log_le_sub_one_of_pos (show 0 < √(√(√(N:ℝ))) by positivity)
  rw [log_sqrt (sqrt_nonneg _),log_sqrt (sqrt_nonneg _),log_sqrt h0.le] at he
  have hm := mul_le_mul (le_abs_self A)
    (show log N ≤ 8*√(√(√(N:ℝ))) by linarith) (log_nonneg hh) (abs_nonneg A)
  have hv := mul_le_mul_of_nonneg_right h (sqrt_nonneg (√(√(N:ℝ))))
  rw [mul_self_sqrt (sqrt_nonneg _)] at hv
  linarith only [hm,hv]

theorem least_scale (hc : 0 < c) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℝ, 1 ≤ d → (K:ℝ) ≤ d →
      c/64*√(K:ℝ)*log N ≤ √d*(c/32 * Cuts.ell N d + 1) := by
  filter_upwards [log_quarter (c/64*√(K:ℝ)),eventually_ge_atTop 1] with N h hn
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hh
  intro d hd hk
  have hd0 := zero_lt_one.trans_le hd
  by_cases hu : d ≤ √(N:ℝ)
  · have he := log_le_log hd0 hu
    rw [log_sqrt hp.le] at he
    have ht : log N / 2 ≤ Cuts.ell N d := by
      unfold Cuts.ell
      rw [log_div hp.ne' hd0.ne']
      linarith [le_max_right (0:ℝ) (log N-log d)]
    have hb := mul_le_mul (sqrt_le_sqrt hk) ht (div_nonneg (log_nonneg hh) (by norm_num)) (sqrt_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hb hc.le,sqrt_nonneg d]
  · exact h.trans ((sqrt_le_sqrt (not_le.mp hu).le).trans
      (le_mul_of_one_le_right (sqrt_nonneg _) (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (Cuts.ell_pos _ _).le))))

theorem selected_depth (hk : 2 ≤ K) {i : ℤ} (hi : i ∈ Pattern.win n) :
    1 ≤ radius n K - |(i:ℝ)| ∧ (K:ℝ) ≤ radius n K - |(i:ℝ)| := by
  have h1 : (2:ℝ) ≤ K := by exact_mod_cast hk
  have h2 : |(i:ℝ)| ≤ n := by exact_mod_cast (abs_le.mpr (Pattern.mem_win.mp hi))
  unfold radius
  constructor <;> linarith

end Mimics.Endpoint
