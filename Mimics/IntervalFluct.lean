module

public import Mimics.WholeCells
public import Mimics.WeightedNoise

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

def distFactor (N : ℕ) (t d : ℝ) := 1 + max 0 (log (2*t/d)) + log (2+Cuts.ell N t)

theorem dist_one (N : ℕ) (t d : ℝ) : 1 ≤ distFactor N t d := by
  have hl := Cuts.ell_one N t
  unfold distFactor
  linarith [le_max_left (0:ℝ) (log (2*t/d)),log_nonneg (show 1 ≤ 2+Cuts.ell N t by linarith)]

theorem dist_factor (hl : 0 < l) (hd : (l:ℝ) ≤ d) (ht : d ≤ 2*t) (N : ℕ) :
    √(l:ℝ)*√(Cuts.factor N t l) ≤ 2*√d*√(distFactor N t d) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hp := hl'.trans_le hd
  have ht' : 0 < t := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hp hl')
  have hu := mul_le_mul_of_nonneg_left hh hl'.le
  rw [mul_sub,mul_div_cancel₀ _ hl'.ne',mul_one] at hu
  have hv : Cuts.factor N t l = distFactor N t d + log (d/l) := by
    have h1 := log_nonneg ((one_le_div hl').mpr (hd.trans ht))
    have h2 := log_nonneg ((one_le_div hp).mpr ht)
    unfold Cuts.factor distFactor
    rw [max_eq_right h1,max_eq_right h2,log_div (by positivity) hl'.ne',
      log_div (by positivity) hp.ne',log_div hp.ne' hl'.ne']
    ring
  have hb := dist_one N t d
  have he := Cuts.factor_one N l t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hl'.le,sq_sqrt hp.le,
    sq_sqrt (zero_le_one.trans hb),sq_sqrt (zero_le_one.trans he),hv]
  nlinarith [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hb),
    le_mul_of_one_le_right hp.le hb]

theorem interval_real (hh : Cuts.Intervals N D C w) (hc : 0 < C) (ht : 1 ≤ t) (ht' : t ≤ 8*N)
    (hi : j+l ≤ D) (hl : (l:ℝ) ≤ d) (hd : d ≤ 2*t)
    (hj : 0 < l → (↑(j+l-1:ℕ):ℝ) ≤ 2*t) :
    |Cuts.mass w j l| ≤ 2*C*√d*√(distFactor N t d) := by
  by_cases hp : 0 < l
  · apply (hh t ht ht' j l hp hi (hj hp)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (dist_factor hp hl hd N) hc.le).trans_eq (by ring)
  · rw [Nat.eq_zero_of_not_pos hp,Cuts.mass,add_zero,Finset.Ico_self,Finset.sum_empty,abs_zero]
    positivity

theorem gint (h : ComponentData N n K H c C b e v) (side : Bool)
    (ht : 1 ≤ t) (ht' : t ≤ 8*N) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2*radius n K)
    (hu : q ≤ 2*t) :
    |∫ u in p..q, errorField n K side e v u| ≤
      errorConst K C * (1+√(q-p)*√(distFactor N t (q-p))) := by
  have hc := h.pos
  obtain ⟨i,l,hi,hl,hj,ha⟩ := clipped_mass (by positivity) h.cap hp hpq hq side
  have hm := interval_real (h.fluct side).1 hc ht ht' hi hl (by linarith) (fun h => (hj h).trans hu)
  have hv := toward_primitive h side ⟨hp,hpq.trans hq⟩ ⟨hp.trans hpq,hq⟩
  rw [error_expand,intervalIntegral.integral_add
    (interval_inward (by positivity) h.cap K side p q) (residual_int h side p q)]
  have h1 : 2*C ≤ errorConst K C := by
    unfold errorConst;nlinarith [mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) hc.le]
  have h2 : 2*(1+2*C)*(K+2:ℝ)+(22+12*(K:ℝ)) ≤ errorConst K C := by
    unfold errorConst;nlinarith [mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) hc.le]
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ √(q-p)*√(distFactor N t (q-p)) by positivity)
  rw [abs_le] at ha hm hv ⊢
  constructor <;> linarith only [ha,hm,hv,h2,h3]

end Mimics.Endpoint
