module

public import Mimics.LocalDecay
public import Mimics.GoodTargets

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


def psi (r : ℕ) := (1+r:ℝ)^(3/4:ℝ) * log (2+r)
def major (C : ℝ) := 480*C + 80
def ceilingCost (C γ : ℝ) := major C * (major C / speed γ)^31

theorem log_boost {r : ℕ} (hr : 0 < r) :
    psi r ≤ 240 * (r:ℝ)^(31/40:ℝ) := by
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h (x q p : ℝ) (hq : 1 ≤ q) (hl : 0 ≤ x) (hu : x ≤ q*r) (hb : 0 ≤ p) (ht : p ≤ 1) :
      x ^ p ≤ q * (r:ℝ)^p := by
    apply (Real.rpow_le_rpow hl hu hb).trans
    rw [Real.mul_rpow (by linarith) (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le hq ht) (by positivity)
  have h1 := h (1+r) 2 (3/4) (by norm_num) (by positivity) (by linarith) (by norm_num) (by norm_num)
  have h2 : log (2+r) ≤ 120 * (r:ℝ)^(1/40:ℝ) := by
    apply (Real.log_le_rpow_div (by positivity : 0 ≤ (2:ℝ)+r) (by norm_num : (0:ℝ)<1/40)).trans
    linarith [h (2+r) 3 (1/40) (by norm_num) (by positivity) (by linarith) (by norm_num) (by norm_num)]
  refine (mul_le_mul h1 h2 (Real.log_nonneg (by linarith)) (by positivity)).trans ?_
  rw [show (31/40:ℝ) = 3/4+1/40 by norm_num,Real.rpow_add (by positivity : (0:ℝ) < r)]
  exact le_of_eq (by ring)

theorem cap_power {C : ℝ} (hc : 0 ≤ C) (hg : 0 < γ) {r : ℕ} (hr : 0 < r) :
    major C * (r:ℝ)^(31/40:ℝ) - speed γ * (r:ℝ)^(4/5:ℝ) ≤ ceilingCost C γ := by
  let z := (r:ℝ)^(1/40:ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : (r:ℝ)^(31/40:ℝ) = z^31 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ r)]; norm_num
  have hw : (r:ℝ)^(4/5:ℝ) = z * z^31 := by
    rw [← he]
    unfold z
    rw [← Real.rpow_add (by positivity : (0:ℝ) < r)]
    norm_num
  rw [hw,he]
  have hv := speed_pos hg
  have hp : 0 ≤ major C := by unfold major; positivity
  by_cases hd : z ≤ major C / speed γ
  · apply (sub_le_self _ (by positivity)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hd _) hp
  have h := (div_lt_iff₀ hv).mp (lt_of_not_ge hd)
  apply le_trans _ (show 0 ≤ ceilingCost C γ by unfold ceilingCost; positivity)
  linarith [mul_le_mul_of_nonneg_right h.le (by positivity : 0 ≤ z^31)]

theorem decays {C : ℝ} (hc : 0 ≤ C) (hg : 0 < γ) {r : ℕ} (hr : 0 < r) :
    exp (2*C*psi r - speed γ * (r:ℝ)^(4/5:ℝ)) ≤ exp (ceilingCost C γ) / (r:ℝ)^2 := by
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : log (r:ℝ) ≤ 40 * (r:ℝ)^(31/40:ℝ) := by
    apply (Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ r) (by norm_num : (0:ℝ)<1/40)).trans
    linarith [Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/40:ℝ) ≤ 31/40)]
  have hh := cap_power hc hg hr
  unfold major at hh
  rw [le_div_iff₀ (by positivity),← Real.exp_log (by positivity : (0:ℝ)<(r:ℝ)^2),← exp_add,
    exp_le_exp,Real.log_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left (log_boost hr) hc]

end Mimics.Quad
