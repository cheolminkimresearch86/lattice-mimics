module

public import Mimics.WholeTail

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

def errorField (n K : ℕ) (side : Bool) (e v : ℕ → ℝ) :=
  toward (radius n K) side (noise n K e v)

def errorConst (K : ℕ) (C : ℝ) := 100*((K:ℝ)+1)*(C+1)
def tailScale (N : ℕ) (t : ℝ) := Cuts.ell N t ^ (3/4:ℝ)

theorem errorConst_large (hc : 0 < C) (K : ℕ) :
    2*(1+2*C)*((K:ℝ)+1) + C + (22+12*(K:ℝ)) ≤ errorConst K C := by
  unfold errorConst;nlinarith [mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) hc.le]

theorem scale_one (N : ℕ) (t : ℝ) : 1 ≤ tailScale N t :=
  Real.one_le_rpow (Cuts.ell_one N t) (by norm_num)

theorem weighted_truncated (hh : Cuts.WeightedTails N D C w) (hc : 0 < C)
    (ht : 1 ≤ t) : |Cuts.weighted D (min D ⌈t⌉₊) w| ≤ C * tailScale N t := by
  by_cases hu : t ≤ (↑(D-1:ℕ):ℝ)
  · rw [min_eq_right ((Nat.ceil_le.mpr hu).trans (Nat.sub_le _ _))]
    exact hh t ht hu
  · have hj := Nat.le_ceil t
    have hm : D ≤ ⌈t⌉₊ := by
      have hg : D-1 < ⌈t⌉₊ := by exact_mod_cast (not_le.mp hu).trans_le hj
      omega
    rw [min_eq_left hm,Cuts.weighted,Finset.Ico_self,Finset.sum_empty,abs_zero]
    exact mul_nonneg hc.le (zero_le_one.trans (scale_one _ _))

theorem error_expand (n K : ℕ) (side : Bool) (e v : ℕ → ℝ) :
    errorField n K side e v = fun t => inward n K side e t +
      toward (radius n K) side (cells n K v) t := rfl

theorem residual_int (h : ComponentData N n K H c C b e v) (side : Bool) (p q : ℝ) :
    IntervalIntegrable (toward (radius n K) side (cells n K v)) volume p q :=
  any_interval ((cells_meas _ _ _).comp (tip_cont _ _).measurable) (A:=3) (fun _ => h.small _) p q

theorem error_int (h : ComponentData N n K H c C b e v) (side : Bool) (p q : ℝ) :
    IntervalIntegrable (errorField n K side e v) volume p q := by
  have hc := h.pos
  exact (interval_inward (by positivity) h.cap K side p q).add (residual_int h side p q)

theorem error_cap (h : ComponentData N n K H c C b e v) (side : Bool) (t : ℝ) :
    |errorField n K side e v t| ≤ 4 + 2*C := by
  have hc := h.pos
  rw [error_expand]
  apply (abs_add_le _ _).trans
  apply (add_le_add (inward_bound (by positivity) h.cap K side t) (h.small _)).trans_eq
  ring

theorem gtail (h : ComponentData N n K H c C b e v) (side : Bool)
    (ht : 1 ≤ t) (hu : t ≤ 2*radius n K) :
    |∫ u in t..2*radius n K, weightedFn (errorField n K side e v) u| ≤
      errorConst K C * tailScale N t := by
  have hc := h.pos
  have hp := zero_lt_one.trans_le ht
  have hq := hp.trans_le hu
  have hi := weight_interval (interval_inward (by positivity) h.cap K side _ _) hp hq
  have hj := weight_interval (residual_int h side _ _) hp hq
  have he := weighted_error (by positivity) h.cap ht hu side
  have hw := weighted_truncated (h.fluct side).2 hc ht
  have hf := weight_residual h side ht hu le_rfl
  have hh := errorConst_large hc K
  have hv := mul_le_mul_of_nonneg_right hh (zero_le_one.trans (scale_one N t))
  have hg := le_mul_of_one_le_right (by positivity :
    0 ≤ 2*(1+2*C)*((K:ℝ)+1)+(22+12*(K:ℝ))) (scale_one N t)
  rw [error_expand]
  simp only [weightedFn,add_div]
  change |∫ u in t..2*radius n K, weightedFn (inward n K side e) u + weightedFn (toward (radius n K) side (cells n K v)) u| ≤ _
  rw [intervalIntegral.integral_add hi hj]
  apply (abs_add_le _ _).trans
  rw [abs_le] at he hw
  rw [show ∀ x y z : ℝ, |x|+|y| ≤ z ↔ |x| ≤ z-|y| from fun _ _ _ => le_sub_iff_add_le.symm,abs_le]
  constructor <;> linarith only [he,hw,hv,hg,hf]

end Mimics.Endpoint
