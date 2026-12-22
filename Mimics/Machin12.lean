module

public import Mimics.PowerSum12

@[expose] public section
noncomputable section
open Real
namespace Mimics.Cert
set_option maxHeartbeats 1200000

def close (a : ℤ) (b : ℕ) (c : ℤ) (d k : ℕ) : Bool :=
  decide (2*k*(a*d - c*b).natAbs ≤ b*d)

theorem close_spec {a c : ℤ} {b d k : ℕ} (hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (h : close a b c d k = true) :
    |(a:ℝ)/b - (c:ℝ)/d| ≤ 1/(2*k) := by
  have hh : (2:ℝ)*k*((a*d-c*b).natAbs : ℝ) ≤ (b:ℝ)*d := by
    exact_mod_cast of_decide_eq_true h
  rw [Nat.cast_natAbs, Int.cast_abs] at hh
  push_cast at hh
  have eq : (a:ℝ)/b - (c:ℝ)/d = (a*d - c*b : ℝ) / (b*d) := by field_simp
  rw [eq, abs_div,abs_of_pos (by positivity : (0:ℝ)<b*d)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def pn : ℕ := 31415926535897932384626433832795028841971693993751058210
def pq : ℕ := 10^55
def pi0 : ℝ := (pn:ℝ)/pq
def topM : ℤ := 16 * num atanW 1 5 41 * den 239 41 - 4 * num atanW 1 239 41 * den 5 41
def botM := den 5 41 * den 239 41

theorem machin_check : close topM botM pn pq pq = true := by decide +kernel

theorem pq_pos : 0 < pq := by unfold pq; positivity
theorem pn_pos : 0 < pn := by unfold pn; positivity

theorem pi0_bounds : 3 < pi0 ∧ pi0 < 4 := by norm_num [pi0,pn,pq]

theorem machin_round :
    |(16 * trunc atanW (1/5) 41 - 4 * trunc atanW (1/239) 41) - pi0| ≤
      1 / (2 * (10:ℝ)^55) := by
  have h5 := den_pos (show 0 < 5 by decide) 41
  have h239 := den_pos (show 0 < 239 by decide) 41
  have h := close_spec (Nat.mul_pos h5 h239) pq_pos pq_pos machin_check
  have he : (topM:ℝ)/botM =
      16 * trunc atanW (1/5) 41 - 4 * trunc atanW (1/239) 41 := by
    unfold topM botM
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      trunc_exact _ _ _ _ (by decide),trunc_exact _ _ _ _ (by decide)]
    push_cast
    field_simp
  unfold botM at he
  rw [he,Int.cast_natCast] at h
  simpa only [pi0,pq,Nat.cast_pow,Nat.cast_ofNat] using h

theorem pi_error : |π - pi0| < 1/(10:ℝ)^54 := by
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [← one_div,← one_div 239] at h
  have h5 := abs_le.mp (atan_error (show (1/5:ℝ) ∈ Set.Ico (0:ℝ) 1 by constructor <;> norm_num))
  have h239 := abs_le.mp (atan_error (show (1/239:ℝ) ∈ Set.Ico (0:ℝ) 1 by constructor <;> norm_num))
  have hm := abs_le.mp machin_round
  rw [abs_lt]
  constructor <;> linarith only [h,h5.1,h5.2,h239.1,h239.2,hm.1,hm.2]

theorem sin_tail : (2:ℝ)^63 / (63:ℕ).factorial < 1/(10:ℝ)^54 := by
  rw [div_lt_div_iff₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)]
  exact_mod_cast (show (2:ℕ)^63 * 10^54 < 1*Nat.factorial 63 by decide +kernel)

end Mimics.Cert
