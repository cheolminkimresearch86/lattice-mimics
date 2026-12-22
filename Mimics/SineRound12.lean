module

public import Mimics.Machin12

@[expose] public section
noncomputable section
open Real
namespace Mimics.Cert
set_option maxHeartbeats 800000

def unit : ℕ := 10^38
def scale : ℕ := 3 * unit
def cut (z : ℤ) : ℤ := if z < 0 then -1 else 1
def offset (u v k d : ℕ) : ℤ := (u:ℤ)*d - (k:ℤ)*v
def arg (v : ℕ) (z : ℤ) : ℝ := (z.natAbs:ℝ) / v * pi0
def signed (k v : ℕ) (z : ℤ) : ℝ :=
  (-1:ℝ)^k * (cut z:ℝ) * trunc oneW (arg v z) 30

theorem cut_abs (z : ℤ) : |(cut z:ℝ)| = 1 := by unfold cut;split <;> norm_num

theorem unit_pos : 0 < unit := by unfold unit;positivity

theorem scale_pos : 0 < scale := Nat.mul_pos (by decide) unit_pos

theorem reduced {u v d k : ℕ} {z : ℤ} (hv : 0 < v) (hz : z = offset u v k d)
    (h : 2*z.natAbs ≤ v) :
    |sin (π*(u/(v:ℝ))*d) - signed k v z| < 2/(10:ℝ)^54 := by
  let t : ℝ := (z:ℝ)/v
  have ht : t = (u/(v:ℝ))*d-k := by
    dsimp [t]
    rw [hz,offset]
    push_cast
    field_simp
  have hab : |t| = (z.natAbs:ℝ) / v := by
    rw [Nat.cast_natAbs, Int.cast_abs, show t = (z:ℝ)/v from rfl,abs_div,abs_of_pos (by positivity : (0:ℝ)<v)]
  have hw : |t| ≤ 1/2 := by
    rw [hab,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast h
  have ha : arg v z = |t| * pi0 := by rw [arg,hab]
  have hx : arg v z ∈ Set.Icc (0:ℝ) 2 := by
    rw [ha]
    have hp := pi0_bounds
    constructor
    · exact mul_nonneg (abs_nonneg _) (by linarith)
    nlinarith [abs_nonneg t]
  have he : t * pi0 = cut z * arg v z := by
    rw [ha,←mul_assoc]
    have hc : (cut z:ℝ) * |t| = t := by
      unfold cut
      split
      · rename_i hn
        have hn' : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn.le) (by positivity)
        simp [abs_of_nonpos hn']
      · rename_i hn
        have hn' : 0 ≤ t := div_nonneg (by exact_mod_cast le_of_not_gt hn) (by positivity)
        simp [abs_of_nonneg hn']
    rw [hc]
  have hs : sin (t*pi0) = (cut z:ℝ) * sin (arg v z) := by
    rw [he]
    unfold cut
    split <;> simp
  have hdiff : |sin (t*π) - sin (t*pi0)| < 1/(10:ℝ)^54 := by
    apply lt_of_le_of_lt (abs_sin_sub_sin_le _ _)
    rw [←mul_sub,abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith : |t| ≤ 1)) pi_error
  have he' : sin (π*(u/(v:ℝ))*d) = (-1:ℝ)^k*sin (t*π) := by
    rw [show π*(u/(v:ℝ))*d=t*π+k*π by rw [ht];ring,sin_add_nat_mul_pi]
  have ht' : |sin (t*pi0) - (cut z:ℝ) * trunc oneW (arg v z) 30| < 1/(10:ℝ)^54 := by
    rw [hs,←mul_sub,abs_mul,cut_abs,one_mul]
    exact lt_of_le_of_lt (sine_error hx) sin_tail
  rw [he',signed,mul_assoc,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact lt_of_le_of_lt (abs_sub_le _ (sin (t*pi0)) _) (by linarith)

theorem reciprocal_error {d : ℕ} (hd : 0 < d) (x b : ℝ)
    (h : |sin x - b| < 2/(10:ℝ)^54) :
    |-sin x / (π*d) - -b/(pi0*d)| < 1/(10:ℝ)^52 := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp := pi_gt_three
  have hq := pi0_bounds.1
  have w : 1 ≤ π * pi0 * d := by
    have h2 : 1 ≤ π*pi0 := by nlinarith
    nlinarith
  have w' : 1 ≤ pi0*d := by nlinarith
  have hδ : |-sin x/(π*d) - -sin x/(pi0*d)| < 1/(10:ℝ)^54 := by
    have hp' : 0 < pi0 := by linarith
    rw [show -sin x/(π*d) - -sin x/(pi0*d) = sin x * (π-pi0) / (π*pi0*d) by field_simp;ring,
      abs_div,abs_mul,abs_of_pos (by linarith : 0 < π*pi0*d)]
    apply lt_of_le_of_lt (div_le_self (by positivity) w)
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) pi_error
  have hε : |-sin x/(pi0*d) - -b/(pi0*d)| < 2/(10:ℝ)^54 := by
    rw [←sub_div,show -sin x - -b = -(sin x - b) by ring,abs_div,abs_neg,abs_of_pos (by linarith : 0 < pi0*d)]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) w') h
  exact lt_of_le_of_lt (abs_sub_le _ (-sin x/(pi0*d)) _) (by linarith)

end Mimics.Cert
