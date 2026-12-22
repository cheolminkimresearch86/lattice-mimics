module

public import Mimics.AbelScale

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t r k : ℕ} {x y d q B : ℝ}


def sn (M : ℕ) (x : ℝ) := |sin (angle M x)|

theorem sn_neg (M : ℕ) (x : ℝ) : sn M (-x) = sn M x := by simp [sn,angle,neg_div]

theorem sn_sub (hm : 0 < M) (x : ℝ) : sn M (M-x) = sn M x := by
  rw [sn,show angle M (M-x) = π - angle M x by unfold angle;field_simp, Real.sin_pi_sub];rfl

theorem sn_period (hm : 0 < M) (x : ℝ) : sn M (x+M) = sn M x := by
  rw [show x+M=M- -x by ring,sn_sub hm,sn_neg]

theorem sn_diff (M : ℕ) (x y : ℝ) : sn M (x-y) ≤ sn M x + sn M y := by
  rw [sn,show angle M (x-y) = angle M x - angle M y by unfold angle;ring, Real.sin_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem sn_shift (M : ℕ) (x d : ℝ) : |sn M (x-d) - sn M x| ≤ sn M d := by
  have h := sn_diff M (x-d) (-d)
  rw [sn_neg,sub_neg_eq_add,sub_add_cancel] at h
  exact abs_le.mpr ⟨by linarith,by linarith [sn_diff M x d]⟩

theorem sn_low (hm : 0 < M) (hx : 0 ≤ x) (hh : x ≤ M/2) :
    2*x/M ≤ sn M x := by
  rw [sn,show 2*x/M = 2/π * angle M x by unfold angle;field_simp]
  apply le_trans _ (le_abs_self _)
  apply Real.mul_le_sin (by unfold angle;positivity)
  rw [angle,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hh pi_pos.le]

theorem sn_unit (hm : 0 < M) (hx : 1/2 ≤ |x|) (hu : |x| ≤ M - 1/2) :
    (1:ℝ)/M ≤ sn M x := by
  have he : sn M |x| = sn M x := by
    rw [abs_eq_max_neg]; cases le_total x (-x) with
    | inl h => rw [max_eq_right h,sn_neg]
    | inr h => rw [max_eq_left h]
  rw [← he]
  rcases le_total |x| (M/2:ℝ) with h|h
  · apply le_trans _ (sn_low hm (abs_nonneg x) h)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [← sn_sub hm |x|]
  exact le_trans (div_le_div_of_nonneg_right (by linarith : (1:ℝ) ≤ 2*(M-|x|)) (by positivity))
    (sn_low hm (by linarith) (by linarith))

theorem sn_upper {d : ℕ} (hm : 0 < M) (hd : d < M) (hr : min d (M-d) = r) :
    sn M d ≤ 4*(r:ℝ)/M := by
  have he : sn M d = sn M r := by
    rw [← hr]
    cases le_total d (M-d) with
    | inl h => rw [min_eq_left h]
    | inr h => rw [min_eq_right h,Nat.cast_sub hd.le,sn_sub hm]
  rw [he,sn]
  apply (abs_sin_le_abs).trans
  rw [abs_of_nonneg (by unfold angle; positivity : 0 ≤ angle M r),angle]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity)) (by positivity)

def ray (M : ℕ) (d x : ℝ) :=
  if x = 0 ∨ x = d then 0 else log (sn M (x-d)) - log (sn M x)

theorem log_shift {a b p u : ℝ} (hp : 0 < p) (ha : p ≤ a) (hb : p ≤ b)
    (h : |a-b| ≤ u) : |log a - log b| ≤ log (1+u/p) := by
  have hu := (abs_nonneg _).trans h
  have he (x y : ℝ) (hx : p ≤ x) (hy : p ≤ y) (hh : x-y ≤ u) :
      log x - log y ≤ log (1+u/p) := by
    have h1 := hp.trans_le hx
    have h2 := hp.trans_le hy
    rw [← log_div h1.ne' h2.ne']
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ (y+u)/y := div_le_div_of_nonneg_right (by linarith) h2.le
      _ ≤ _ := by rw [add_div,div_self h2.ne'];gcongr
  exact abs_le.mpr ⟨by linarith [he b a hb ha (by linarith [(abs_le.mp h).1])],
    he a b ha hb (abs_le.mp h).2⟩

end Mimics.Quad
