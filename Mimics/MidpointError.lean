module

public import Mimics.LogMidpoint

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {x y : ℝ} {n k d : ℕ}
theorem log_cubic (hx : 0 ≤ x) (hy : 1<y) (h : y*x ≤ 1) :
    |log ((1+x)/(1-x))-2*x| * y ≤ 2/(y^2-1) := by
  have hp : 0 < y := by linarith
  have hx' : x<1 := by nlinarith
  have h1 : 0<1-x^2 := by nlinarith
  have h2 : 0<y^2-1 := by nlinarith
  have ht := sum_range_sub_log_div_le (show |x| < 1 by simpa [abs_of_nonneg hx]) 1
  norm_num [abs_of_nonneg hx] at ht
  rw [show log ((1+x)/(1-x))-2*x = 2*(1/2*log ((1+x)/(1-x))-x) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ)≤2)) hp.le)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ h1 h2]
  have h3 := mul_le_mul_of_nonneg_right h (show 0 ≤ x^2*(y^2-1) by positivity)
  have h4 := pow_le_pow_left₀ (by positivity : 0≤y*x) h 2
  linarith only [h3,h4]
theorem multiple_sin (n : ℕ) (x : ℝ) : |sin (n*x)| ≤ n*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

def sinK (d k n : ℕ) := sin ((2*n+1)*angleK d k)
def symbol (d k : ℕ) := ∑ n ∈ Ico 1 d, diff (2*d) n * sinK d k n
theorem approx_error (k : ℕ) (hn : n ∈ Ico 1 d) :
    |(diff (2*d) n - 2*approx d n)*sinK d k n| ≤
      (1/(n:ℝ)-1/((n+1:ℕ):ℝ))*(|sin (angleK d k)|/2) := by
  obtain ⟨hi,hj⟩ := mem_Ico.mp hn
  have h0 : 0<n := hi
  have hh := approx_range hj
  have hy : 1 < 2*(n:ℝ)+1 := by
    have : (0:ℝ)<n := by positivity
    linarith
  have hs := log_cubic hh.1 hy hh.2
  have hm := multiple_sin (2*n+1) (angleK d k)
  push_cast at hm
  rw [abs_mul,sinK,diff_formula hi hj]
  apply le_trans (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  rw [show (2*(n:ℝ)+1)^2-1=4*n*(n+1) by ring,Nat.cast_succ]
  exact le_of_eq (by field_simp;ring)

theorem symbol_error (hd : 0<d) (k : ℕ) :
    |symbol d k - ∑ n ∈ Ico 1 d, 2*approx d n * sinK d k n| ≤ |sin (angleK d k)|/2 := by
  rw [symbol,← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun n hn => approx_error k hn)).trans
  rw [← sum_mul]
  apply mul_le_of_le_one_left (by positivity)
  have he := sum_Ico_sub (fun n : ℕ => (1:ℝ)/n) (show 1 ≤ d from hd)
  rw [sum_sub_distrib] at he ⊢
  rw [Nat.cast_one,div_one] at he
  linarith only [he,show 0≤(1:ℝ)/d by positivity]

end Mimics.Cuts
