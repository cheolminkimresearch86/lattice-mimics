module

public import Mimics.DyadicPrefix

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {N D s q i a l : ℕ} {f : ℕ → ℝ} {t B : ℝ}
def factor (N : ℕ) (t : ℝ) (l : ℕ) :=
  1 + max 0 (log (2*t/l)) + log (2+ell N t)
def Intervals (N D : ℕ) (C : ℝ) (f : ℕ → ℝ) :=
  ∀ (t : ℝ), 1 ≤ t → t ≤ 8*N → ∀ a l : ℕ, 0 < l → a+l ≤ D → ↑(a+l-1:ℕ) ≤ 2*t →
    |mass f a l| ≤ C*√(l:ℝ)*√(factor N t l)
theorem factor_one (N l : ℕ) (t : ℝ) : 1 ≤ factor N t l := by
  unfold factor
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (le_max_left _ _))
    (log_nonneg (by linarith [ell_one N t]))
theorem band_factor (N : ℕ) (ht : 0<t) (hs : 0<s) (hl : s ≤ l) (hu : l ≤ 2*s)
    (hq : (q:ℝ)*s ≤ 2*t+2*s) :
    band N s q ≤ 128*√(l:ℝ)*√(factor N t l) := by
  have hlp := hs.trans_le hl
  let z := 2*t/l
  let u := max 0 (log z)
  let v := max 1 z
  have zp : 0 < z := by unfold z;positivity
  have up : 0 ≤ u := le_max_left _ _
  have vp : 1 ≤ v := le_max_left _ _
  have hv : log v ≤ u := by
    unfold v u;rcases le_total 1 z with hh|hh
    · rw [max_eq_right hh];exact le_max_right _ _
    · rw [max_eq_left hh,log_one];exact le_max_left _ _
  have hv' : 2*t ≤ v*l := (div_le_iff₀ (by positivity)).mp (show z ≤ v from le_max_right _ _)
  have hq' : (q:ℝ)+1 ≤ 8*v := by
    apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ) by positivity)
    have hc : (l:ℝ) ≤ 2*s := by exact_mod_cast hu
    nlinarith only [hq,hv',mul_le_mul_of_nonneg_left hc (zero_le_one.trans vp),
      mul_le_mul_of_nonneg_right vp (Nat.cast_nonneg (α:=ℝ) s),Nat.cast_nonneg (α:=ℝ) s]
  have hlog : log ((q:ℝ)+1) ≤ 7+u := by
    refine (log_le_log (by positivity) hq').trans ?_
    rw [log_mul (by norm_num) (by linarith)]
    exact add_le_add (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]) hv
  have he : ell N s ≤ ell N t + u := by
    apply ell_compare N (by positivity) ht up
    refine le_trans (log_le_log (by positivity) (show t/s ≤ z from ?_)) (le_max_right _ _)
    unfold z;rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : (l:ℝ) ≤ 2*s := by exact_mod_cast hu
    nlinarith
  have he' := log_shift (show 1 ≤ 2+ell N t by linarith [ell_one N t])
    (show 0 < 2+ell N s by linarith [ell_one N s]) up (by linarith)
  have hb : budget N s q ≤ 16*factor N t l := by
    change 8+log ((q:ℝ)+1)+log (2+ell N s) ≤ 16*(1+u+log (2+ell N t))
    linarith only [hlog,he',up,log_nonneg (show 1 ≤ 2+ell N t by linarith [ell_one N t])]
  have hroot : √(budget N s q) ≤ 4*√(factor N t l) := by
    rw [sqrt_le_iff]; refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (zero_le_one.trans (factor_one _ _ _))];linarith
  unfold band
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (show (s:ℝ) ≤ l by exact_mod_cast hl)) (by norm_num)) hroot
    (sqrt_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem three_blocks (hB : 0 ≤ B)
    (hp : ∀ r, q ≤ r → r ≤ q+2 → ∀ m ≤ s, |mass f (r*s) m| ≤ B)
    (m : ℕ) (hm : m ≤ 3*s) : |mass f (q*s) m| ≤ 3*B := by
  by_cases h1 : m ≤ s
  · exact (hp q le_rfl (by omega) _ h1).trans (by linarith)
  rw [show m = s+(m-s) by omega,mass_split,show q*s+s=(q+1)*s by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hp q le_rfl (by omega) _ le_rfl) le_rfl).trans
  by_cases h2 : m-s ≤ s
  · linarith [hp (q+1) (by omega) (by omega) _ h2]
  rw [show m-s=s+(m-s-s) by omega,mass_split,show (q+1)*s+s=(q+2)*s by ring]
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  linarith [hp (q+1) (by omega) (by omega) s le_rfl,hp (q+2) (by omega) le_rfl (m-s-s) (by omega)]

theorem all_intervals (h : Aligned N D f) : Intervals N D 10000 f := by
  intro t ht _ a l hl hd ha
  let i := Nat.log 2 l
  let s := 2^i
  let q := a/s
  let B := 10*(128*√(l:ℝ)*√(factor N t l))
  have hB : 0 ≤ B := by unfold B;positivity
  have hs : 0 < s := by unfold s;positivity
  have hl' : s ≤ l := Nat.pow_log_le_self 2 hl.ne'
  have hu : l ≤ 2*s := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) l
    rw [pow_succ'] at hh;exact hh.le
  have hq : q*s ≤ a := Nat.div_mul_le_self _ _
  have hq' : a < q*s+s := Nat.lt_div_mul_add hs
  have hpre : ∀ r, q ≤ r → r ≤ q+2 → ∀ m ≤ s, |mass f (r*s) m| ≤ B := by
    intro r _ hr m hm
    have hr' : r*s ≤ (a+l-1)+2*s := by
      have hh := Nat.mul_le_mul_right s hr
      rw [add_mul] at hh;omega
    have hr'' : (r:ℝ)*s ≤ 2*t+2*s := by
      have hh : (r:ℝ)*s ≤ ↑(a+l-1:ℕ)+2*s := by exact_mod_cast hr'
      linarith
    exact (prefix_dyadic h i (show s ≤ D by omega) r m hm).trans
      (mul_le_mul_of_nonneg_left (band_factor N (by linarith : 0<t) hs hl' hu hr'') (by norm_num))
  have h1 := hpre q le_rfl (by omega) (a-q*s) (by omega)
  have h2 := three_blocks hB hpre (a-q*s+l) (by omega)
  rw [mass_split, Nat.add_sub_of_le hq] at h2
  rw [← add_sub_cancel_left (mass f (q*s) (a-q*s)) (mass f a l)]
  apply (abs_sub _ _).trans
  refine (add_le_add h2 h1).trans ?_
  unfold B;linarith only [show 0 ≤ √(l:ℝ)*√(factor N t l) by positivity]

end Mimics.Cuts
