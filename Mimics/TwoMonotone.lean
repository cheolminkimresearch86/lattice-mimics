module

public import Mimics.IntervalFluct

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

theorem scale_anti (N : ℕ) (hp : 0 < p) (hpq : p ≤ q) : tailScale N q ≤ tailScale N p := by
  have hq := hp.trans_le hpq
  have hh := Cuts.ell_compare N hq hp le_rfl (log_nonpos (by positivity)
    ((div_le_one hq).mpr hpq))
  rw [add_zero] at hh
  exact rpow_le_rpow (Cuts.ell_pos _ _).le hh (by norm_num)

theorem error_const_pos (K : ℕ) (hc : 0 < C) : 0 < errorConst K C := by
  unfold errorConst;positivity

theorem error_const_cap (K : ℕ) (hc : 0 < C) : 4 + 2*C ≤ errorConst K C := by
  linarith [errorConst_large hc K,show 0 ≤ 2*(1+2*C)*((K:ℝ)+1)-2*C by
    nlinarith [mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) hc.le]]

theorem two_tails (h : ComponentData N n K H c C b e v) (side : Bool)
    (ht : 1 ≤ t) (hp : t ≤ p) (hq : p ≤ q) (hu : q ≤ 2*radius n K) :
    |∫ u in p..q, weightedFn (errorField n K side e v) u| ≤ 2 * (errorConst K C * tailScale N t) := by
  have ht0 := zero_lt_one.trans_le ht
  have hp0 := ht0.trans_le hp
  have hq0 := hp0.trans_le hq
  have hm := (error_const_pos K h.pos).le
  have h1 := (gtail h side (ht.trans hp) (hq.trans hu)).trans
    (mul_le_mul_of_nonneg_left (scale_anti N ht0 hp) hm)
  have h2 := (gtail h side (ht.trans (hp.trans hq)) hu).trans
    (mul_le_mul_of_nonneg_left (scale_anti N ht0 (hp.trans hq)) hm)
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (weight_interval (error_int h side _ _) hp0 hq0)
    (weight_interval (error_int h side _ _) hq0 (hq0.trans_le hu))] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

theorem anti_weight (hpq : p ≤ q) (hw : AntitoneOn f (Set.Icc p q)) (hu : 0 ≤ f q)
    (ht : f p ≤ T) (hg : IntervalIntegrable h volume p q)
    (hb : ∀ r ∈ Set.Icc p q, |∫ u in p..r, h u| ≤ A) :
    |∫ u in p..q, f u * h u| ≤ T*A := by
  obtain ⟨r,hr,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hpq hu hw hg
  have hh := hu.trans (hw (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq)
  rw [he,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul ht (hb _ hr) (abs_nonneg _) (hh.trans ht)

theorem mono_weight (hpq : p ≤ q) (hw : MonotoneOn f (Set.Icc p q)) (hu : 0 ≤ f p)
    (ht : f q ≤ T) (hg : IntervalIntegrable h volume p q)
    (hb : ∀ r ∈ Set.Icc p q, |∫ u in r..q, h u| ≤ A) :
    |∫ u in p..q, f u * h u| ≤ T*A := by
  obtain ⟨r,hr,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hpq hu hw hg
  have hh := hu.trans (hw (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq)
  rw [he,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul ht (hb _ hr) (abs_nonneg _) (hh.trans ht)

end Mimics.Endpoint
