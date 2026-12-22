module

public import Mimics.MidpointError

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {d k n : ℕ}
def cosK (d k n : ℕ) := cos ((2*n+1)*angleK d k)
theorem angleK_range (hk : 0<k) (hu : k<2*d) :
    2*stepV d ≤ angleK d k ∧ angleK d k ≤ π-2*stepV d := by
  have hd : 0<d := by omega
  have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh : (k:ℝ)+1 ≤ 2*d := by exact_mod_cast (show k+1 ≤ 2*d from hu)
  have he := stepV_eq hd
  unfold angleK
  constructor <;> nlinarith only [he,mul_le_mul_of_nonneg_right hl (stepV_pos hd).le,
    mul_le_mul_of_nonneg_right hh (stepV_pos hd).le]
theorem sinK_pos (hk : 0<k) (hu : k<2*d) : 0 < sin (angleK d k) := by
  have hh := angleK_range hk hu
  have hv := stepV_pos (by omega : 0<d)
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
theorem cosK_cancel (hk : 0<k) (hu : k<2*d) :
    ∑ n ∈ range d, cosK d k n = 0 := by
  let x := angleK d k
  let f := fun n : ℕ => sin (2*n*x)
  have hh (n : ℕ) : 2*sin x*cosK d k n = f (n+1)-f n := by
    let u := (2*n+1)*x
    have ha : 2*((n+1:ℕ):ℝ)*x = u+x := by unfold u;push_cast;ring
    have hb : 2*(n:ℝ)*x = u-x := by unfold u;ring
    change 2*sin x*cos u = sin _ - sin _
    rw [ha,hb,sin_add,sin_sub];ring
  have he : 2*d*x=k*π := by
    unfold x angleK;linarith only [congrArg (fun z => 2*(k:ℝ)*z) (stepV_eq (by omega : 0<d))]
  apply mul_left_cancel₀ (mul_pos two_pos (sinK_pos hk hu)).ne'
  change 2*sin x * _ = _
  rw [mul_sum,sum_congr rfl (fun n _ => hh n),sum_range_sub,mul_zero]
  simp [f,he,sin_nat_mul_pi]
theorem step_sine (hn : n<d) (k : ℕ) :
    sinK d (k+1) n / tan (mid d n) - sinK d k n / tan (mid d n) =
    cosK d k n + cosK d (k+1) n := by
  let y := mid d n
  let x := (2*n+1)*angleK d k+y
  have he : (2*n+1)*angleK d (k+1) = x+y := by
    unfold x y angleK mid;push_cast;ring
  have he' : (2*n+1)*angleK d k = x-y := by unfold x;ring
  have hy : 0<sin y := sin_pos_of_pos_of_lt_pi (mid_range hn).1 (by
    unfold y;linarith [(mid_range hn).2,pi_pos])
  unfold sinK cosK
  rw [he,he',sin_add x y,sin_sub x y,cos_add x y,cos_sub x y,tan_eq_sin_div_cos]
  change _ / (sin y/cos y) - _ / (sin y/cos y) = _
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  field_simp;ring
theorem half_grid (hk : 0<k) (hu : k<2*d) :
    ∑ n ∈ range d, sinK d k n / tan (mid d n) = (d:ℝ) := by
  have he (j : ℕ) :
      (∑ n ∈ range d, sinK d (j+1) n / tan (mid d n)) -
      (∑ n ∈ range d, sinK d j n / tan (mid d n)) =
      (∑ n ∈ range d, cosK d j n) + ∑ n ∈ range d, cosK d (j+1) n := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun n hn => step_sine (mem_range.mp hn) j
  induction k, hk using Nat.le_induction with
  | base =>
    have hh := he 0
    rw [cosK_cancel (by decide) hu] at hh
    simpa [sinK,cosK,angleK] using hh
  | succ k hk ih =>
    have hh := he k
    rw [cosK_cancel hk (by omega),cosK_cancel (by omega) hu,ih (by omega)] at hh
    linarith
theorem mid_sum (hk : 0<k) (hu : k<2*d) :
    ∑ n ∈ Ico 1 d, 2*approx d n * sinK d k n =
      2*d*tan (stepV d) - 2*sin (angleK d k) := by
  have hd : 0<d := by omega
  have ht := tan_pos_of_pos_of_lt_pi_div_two (stepV_pos hd) (half_range hd)
  have hz : approx d 0 = 1 := by simp [approx,mid,div_self ht.ne']
  rw [sum_Ico_eq_sub _ hd,sum_range_one,hz,show sinK d k 0 = sin (angleK d k) by simp [sinK]]
  have hh := congrArg (fun x => 2*tan (stepV d)*x) (half_grid hk hu)
  rw [mul_sum] at hh
  have h1 (n : ℕ) : 2*approx d n*sinK d k n =
      2*tan (stepV d)*(sinK d k n / tan (mid d n)) := by unfold approx;ring
  simp_rw [h1];rw [hh];ring

end Mimics.Cuts
