module

public import Mimics.PellPair

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Real Work2 Work2.Cutoffs
variable {n p t : ℕ} {x y u b : ℝ}

def lens (y x : ℝ) := 1 + (y^2-x^2)/8

theorem guard_growth (hx : |x| ≤ 1) (hs : 0 < u) (hu : u ≤ 1/2)
    (hy : 1 + 16*u^2 ≤ y) (p : ℕ) :
    exp ((p:ℝ)*u) ≤ 2*cheb p (lens y x) := by
  have hm : 1+4*u^2 ≤ lens y x := by
    unfold lens
    nlinarith [sq_abs x,abs_nonneg x,sq_nonneg (y-1)]
  have hl : 1 ≤ lens y x := by nlinarith
  have ht : 2*u ≤ √((lens y x)^2-1) := by
    apply le_sqrt_of_sq_le
    nlinarith [sq_nonneg (lens y x-1)]
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [small_exp hs.le hu]) _).trans
    (cheb_low p hl)

theorem guard_decay (hy : 1 ≤ y) (hx : y ≤ |x|) (p : ℕ) :
    |cheb p (lens y x)| ≤ (|x|^2)^p := by
  have h := hy.trans hx
  rcases le_total |lens y x| 1 with hl|hl
  · exact (cheb_unit _ hl).trans (one_le_pow₀ (one_le_pow₀ h))
  have hm : lens y x ≤ 1 := by unfold lens;nlinarith [sq_abs x]
  by_cases hu : |lens y x| ≤ 1
  · exact (cheb_unit _ hu).trans (one_le_pow₀ (one_le_pow₀ h))
  have hv : lens y x ≤ 0 := by
    by_contra! he
    rw [abs_of_pos he] at hu
    exact hu hm
  apply (cheb_high p hl).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_of_nonpos hv,sq_abs,lens]
  nlinarith [sq_nonneg y]

theorem sinc_core (hx : |x| ≤ 1) : 2/π ≤ sineKernel (x/2) := by
  have he : sineKernel (x/2) = sineKernel (|x|/2) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_div,sineKernel_neg]
  rw [he]
  rcases (abs_nonneg x).eq_or_lt with hz|hp
  · rw [←hz,zero_div,sineKernel_zero,div_le_iff₀ pi_pos];linarith [pi_gt_three]
  rw [sineKernel_of_ne_zero (by positivity),le_div_iff₀ (by positivity)]
  exact Real.mul_le_sin (by positivity) (by nlinarith [pi_pos])

theorem sinc_exterior (hx : 1 ≤ |x|) : |sineKernel (x/2)| ≤ (2/π)/|x| := by
  have hp : 0 < |x| := by linarith
  rw [sineKernel_of_ne_zero (div_ne_zero (abs_pos.mp hp) (by norm_num)),abs_div,abs_mul,
    abs_div,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans_eq ?_
  field_simp

theorem chi_core (hx : |x| ≤ 1) : 1/2 ≤ chi (x/100) := by
  have h := (abs_le.mp (chi_error (x/100))).2
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<100)] at h
  nlinarith [pi_lt_four,pi_pos]

end Mimics.Pattern
