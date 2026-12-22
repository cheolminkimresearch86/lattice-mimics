module

public import Mimics.AllTests

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {x y u : ℝ} {N D s q r i : ℕ} {f : ℕ → ℝ}
theorem log_shift (hx : 1 ≤ x) (hy : 0 < y) (hu : 0 ≤ u) (h : y ≤ x+u) :
    log y ≤ log x+u := by
  have hp : 0 < x := by linarith
  rw [← sub_le_iff_le_add',← log_div hy.ne' hp.ne']
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  rw [sub_le_iff_le_add,div_le_iff₀ hp];nlinarith
theorem ell_compare (N : ℕ) (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u)
    (h : log (y/x) ≤ u) : ell N x ≤ ell N y+u := by
  by_cases hn : N = 0
  · simp [hn,ell,hu]
  have he : log ((N:ℝ)/x) = log ((N:ℝ)/y) + log (y/x) := by
    rw [log_div (by positivity) hx.ne',log_div (by positivity) hy.ne',log_div hy.ne' hx.ne'];ring
  unfold ell;rw [he,add_assoc,add_le_add_iff_left]
  exact max_le (add_nonneg (le_max_left _ _) hu) (add_le_add (le_max_right _ _) h)
theorem log_two : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
theorem ell_twice (N : ℕ) (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    ell N x ≤ ell N y + 1 :=
  ell_compare N hx hy zero_le_one ((log_le_log (by positivity) ((div_le_iff₀ hx).mpr h)).trans log_two)
theorem child (hs : 0 < s) (hr : r ≤ 2*q+1) (N : ℕ) :
    band N s r ≤ 4/5*band N (2*s) q := by
  have h1 : log ((r:ℝ)+1) ≤ log ((q:ℝ)+1)+1 := by
    have hh : (r:ℝ)+1 ≤ 2*((q:ℝ)+1) := by
      have : (r:ℝ) ≤ 2*q+1 := by exact_mod_cast hr
      linarith
    apply le_trans (log_le_log (by positivity) hh)
    rw [log_mul (by norm_num) (by positivity)];linarith [log_two]
  have h2 : log (2+ell N s) ≤ log (2+ell N (↑(2*s:ℕ)))+1 := by
    have hh := ell_twice N (by positivity : (0:ℝ)<s) (by positivity : (0:ℝ)<↑(2*s:ℕ))
      (by push_cast;exact le_rfl)
    exact log_shift (by linarith [ell_one N (2*s:ℕ)]) (by linarith [ell_one N s])
      zero_le_one (by linarith)
  have hu : budget N s r ≤ (32/25)*budget N (2*s) q := by
    have := budget_le N (2*s) q;unfold budget at *;linarith
  apply (sq_le_sq₀ (band_pos _ _ _) (mul_nonneg (by norm_num) (band_pos _ _ _))).mp
  unfold band
  simp only [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (budget_pos _ _ _).le]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) s)]
theorem mass_split (f : ℕ → ℝ) (a s t : ℕ) :
    mass f a (s+t) = mass f a s + mass f (a+s) t := by
  unfold mass;rw [← add_assoc, sum_Ico_consecutive _ (by omega) (by omega)]
theorem prefix_dyadic (h : Aligned N D f) (i : ℕ) (hi : 2^i ≤ D)
    (q l : ℕ) (hl : l ≤ 2^i) :
    |mass f (q*2^i) l| ≤ 10*band N (2^i) q := by
  induction i generalizing q l with
  | zero =>
    have hl' : l ≤ 1 := hl
    rcases show l=0 ∨ l=1 by omega with rfl|rfl
    · simp only [mass,add_zero,Ico_self,sum_empty,abs_zero]
      exact mul_nonneg (by norm_num) (band_pos _ _ _)
    · exact (h 0 hi q).trans (by linarith [band_pos N (2^0) q])
  | succ i ih =>
    rw [pow_succ'] at hl hi ⊢
    let s := 2^i
    have hs : 0 < s := by unfold s;positivity
    have hd : s ≤ D := by unfold s;omega
    have he : q*(2*s) = (2*q)*s := by ring
    have ht := child (q:=q) hs (show 2*q ≤ 2*q+1 by omega) N
    have hu := band_pos N (2*s) q
    change |mass f (q*(2*s)) l| ≤ 10*band N (2*s) q
    rw [he]
    by_cases hm : l ≤ s
    · exact (ih hd (2*q) l hm).trans (by linarith only [ht,hu])
    · have ha : l-s ≤ s := by unfold s at *;omega
      rw [show l=s+(l-s) by omega,mass_split,show 2*q*s+s=(2*q+1)*s by ring]
      have hh := (h i hd (2*q)).trans ht
      have hh' := (ih hd (2*q+1) _ ha).trans
        (mul_le_mul_of_nonneg_left (child (q:=q) hs le_rfl N) (by norm_num))
      exact (abs_add_le _ _).trans (by linarith only [hh,hh',hu])

end Mimics.Cuts
