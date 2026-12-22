module

public import Mimics.InwardTests

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

def budget (N s q : ℕ) := 8 + log ((q:ℝ)+1) + log (2+ell N s)
def quota (k : ℕ) := 1/(((k:ℝ)+1)*(k+2))
def level (N s q : ℕ) := 16*√(budget N s q)
def band (N s q : ℕ) := 32*√(s:ℝ)*√(budget N s q)
def cutoff (N s : ℕ) := 80*√(ell N s)*√(budget N s 0)
theorem budget_le (N s q : ℕ) : 8 ≤ budget N s q := by
  unfold budget
  linarith only [log_nonneg (show (1:ℝ) ≤ q+1 by simp),
    log_nonneg (show 1 ≤ 2+ell N s by linarith [ell_one N s])]
theorem budget_pos (N s q : ℕ) : 0 < budget N s q := by linarith [budget_le N s q]
theorem quota_pos (k : ℕ) : 0 ≤ quota k := by unfold quota;positivity
theorem quota_sum (n : ℕ) : ∑ k ∈ range n, quota k ≤ 1 := by
  have he (k : ℕ) : quota k = 1/((k:ℝ)+1) - 1/(((k+1:ℕ):ℝ)+1) := by
    unfold quota
    push_cast
    rw [add_assoc,show (1:ℝ)+1=2 by norm_num]
    field_simp
    ring
  simp_rw [he]
  rw [sum_range_sub' (fun k : ℕ => 1/((k:ℝ)+1))]
  simp;positivity
theorem backwards (n : ℕ) : ∑ k ∈ range (n+1), quota (n-k) ≤ 1 := by
  simpa only [Nat.add_sub_cancel] using (sum_range_reflect quota (n+1)).le.trans (quota_sum (n+1))
variable {i N D s k : ℕ}
theorem count_levels (hd : D ≤ 5*N) (hi : i ≤ Nat.log 2 D) (hD : 0<D) :
    ((Nat.log 2 D-i:ℕ):ℝ)+2 ≤ 8*(2+ell N (2^i:ℕ)) := by
  let k := Nat.log 2 D-i
  have h : 2^k * 2^i ≤ D := by
    rw [← pow_add,show k+i=Nat.log 2 D by unfold k;omega]
    exact Nat.pow_log_le_self 2 hD.ne'
  have ht : (2:ℝ)^k ≤ D/((2^i:ℕ):ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  have hu := (log_le_log (by positivity) ht).trans (ratio_log (by positivity) hD hd)
  rw [log_pow] at hu
  have hb : 1/2 ≤ log (2:ℝ) := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  change (k:ℝ)+2 ≤ _
  unfold ell
  linarith only [hu,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) k),
    le_max_left (0:ℝ) (log (N/((2^i:ℕ):ℝ)))]
theorem charge (q : ℕ) (hk : (k:ℝ)+2 ≤ 8*(2+ell N s)) :
    4*exp (-(level N s q ^ 2)/32) ≤ (1/64)*quota k*quota q := by
  let x := (q:ℝ)+1
  let y := 2+ell N s
  have hx : 1 ≤ x := by simp [x]
  have hy : 1 ≤ y := by unfold y;linarith [ell_one N s]
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have hb : 65536 ≤ exp (64:ℝ) := by
    have hh := pow_div_factorial_le_exp 64 (by norm_num : (0:ℝ)≤64) 4
    norm_num [Nat.factorial] at hh
    linarith
  have hb' : ((k:ℝ)+1)*(k+2) ≤ 64*y^2 := by
    have hh : (k:ℝ)+2 ≤ 8*y := hk
    nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hh]
  have hq : ((q:ℝ)+1)*(q+2) ≤ 4*x^2 := by unfold x;nlinarith [Nat.cast_nonneg (α:=ℝ) q]
  have hh : 64+2*log x+2*log y ≤ level N s q ^2/32 := by
    unfold level
    rw [mul_pow,sq_sqrt (budget_pos _ _ _).le]
    change _ ≤ 16^2*(8+log x+log y)/32
    linarith [log_nonneg hx,log_nonneg hy]
  have he := exp_le_exp.mpr hh
  rw [exp_add,exp_add,show (2:ℝ)=↑(2:ℕ) by norm_num,exp_nat_mul,exp_nat_mul,
    exp_log xp,exp_log yp] at he
  rw [neg_div,exp_neg,← div_eq_mul_inv]
  unfold quota
  field_simp
  linarith only [he,mul_le_mul hb' hq (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right hb (show 0≤x^2*y^2 by positivity)]

end Mimics.Cuts
