module

public import Mimics.TwoMonotone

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
theorem dist_real {l : ℝ} (hl : 0 < l) (hd : l ≤ d) (ht : d ≤ 2*t) (N : ℕ) :
    √l*√(distFactor N t l) ≤ 2*√d*√(distFactor N t d) := by
  have hl' := hl
  have hp := hl'.trans_le hd
  have ht' : 0 < t := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hp hl')
  have hu := mul_le_mul_of_nonneg_left hh hl'.le
  rw [mul_sub,mul_div_cancel₀ _ hl'.ne',mul_one] at hu
  have hv : distFactor N t l = distFactor N t d + log (d/l) := by
    have h1 := log_nonneg ((one_le_div hl').mpr (hd.trans ht))
    have h2 := log_nonneg ((one_le_div hp).mpr ht)
    unfold distFactor
    rw [max_eq_right h1,max_eq_right h2,log_div (by positivity) hl'.ne',
      log_div (by positivity) hp.ne',log_div hp.ne' hl'.ne']
    ring
  have hb := dist_one N t d
  have he := dist_one N t l
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hl'.le,sq_sqrt hp.le,
    sq_sqrt (zero_le_one.trans hb),sq_sqrt (zero_le_one.trans he),hv]
  nlinarith [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hb),
    le_mul_of_one_le_right hp.le hb]


theorem interval_smaller (h : ComponentData N n K H c C b e v)
    (side : Bool) (hd : 1 ≤ d) (hd' : d ≤ 8*N) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 2*radius n K) (hu : q ≤ 2*d) (hs : q-p ≤ s) (hsd : s ≤ 2*d) :
    |∫ u in p..q, errorField n K side e v u| ≤
      4*errorConst K C*√s*√(distFactor N d s) := by
  have ha := error_const_pos K h.pos
  have hb := one_le_sqrt.mpr (dist_one N d s)
  have h0 := sub_nonneg.mpr hpq
  by_cases h1 : 1 ≤ q-p
  · have ht := gint h side hd hd' hp hpq hq hu
    have hh := dist_real (zero_lt_one.trans_le h1) hs hsd N
    have hc := one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr h1)
      (one_le_sqrt.mpr (dist_one N d (q-p)))
    apply ht.trans
    rw [show 4*errorConst K C*√s*√(distFactor N d s)=
      errorConst K C*(4*(√s*√(distFactor N d s))) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · have hh : q-p ≤ √s := le_sqrt_of_sq_le (by nlinarith)
    apply (bounded_piece (error_cap h side) p q).trans
    rw [abs_of_nonneg h0]
    apply (mul_le_mul (error_const_cap K h.pos) hh h0 ha.le).trans
    have hy := le_mul_of_one_le_right (show 0 ≤ errorConst K C * √s by positivity) hb
    nlinarith only [hy,show 0 ≤ errorConst K C * √s by positivity]

end Mimics.Endpoint
