module

public import Mimics.BinaryHoeffding

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

def Z (p s : ℝ) := 1-p+p*exp s
def post (p s : ℝ) := p*exp s/Z p s
def delta (p s : ℝ) := post p s - p
def LR (p s : ℝ) (b : Bool) := (if b then exp s else 1)/Z p s
def coin (p : ℝ) (b : Bool) := if b then p else 1-p

variable {p s t d : ℝ}

theorem Zpos (hp : p ∈ Set.Icc (0:ℝ) 1) (s : ℝ) : 0 < Z p s := by
  unfold Z
  rcases hp.1.eq_or_lt with h|h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (by positivity)

theorem post_mem (hp : p ∈ Set.Icc (0:ℝ) 1) (s : ℝ) : post p s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg hp.1 (exp_pos _).le) (Zpos hp s).le,
    (div_le_one (Zpos hp s)).mpr (by unfold Z; linarith [hp.2])⟩

theorem LR_coin (hp : p ∈ Set.Icc (0:ℝ) 1) (s : ℝ) (b : Bool) :
    coin p b * LR p s b = coin (post p s) b := by
  have h := (Zpos hp s).ne'
  cases b <;> simp only [coin,LR,post,Bool.false_eq_true,↓reduceIte] <;>
    field_simp; unfold Z; ring

theorem dZ (p s : ℝ) : HasDerivAt (Z p) (p*exp s) s :=
  ((hasDerivAt_exp s).const_mul p).const_add _

theorem dpost (hp : p ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    HasDerivAt (post p) (post p s*(1-post p s)) s := by
  convert ((hasDerivAt_exp s).const_mul p).div (dZ p s) (Zpos hp s).ne' using 1
  · rfl
  unfold post
  have hv := (Zpos hp s).ne'
  field_simp

theorem delta_bounds (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    0 ≤ delta p s ∧ delta p s ≤ s/4 := by
  have he : post p 0 = p := by simp [post,Z]
  rcases hs.eq_or_lt with h|h
  · simp [delta,← h,he]
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun u _ => (dpost hp u).continuousAt.continuousWithinAt) (fun u _ => dpost hp u)
  rw [he,sub_zero,eq_div_iff h.ne'] at hx
  have hu := post_mem hp x
  unfold delta
  rw [← hx]
  refine ⟨mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) hs,?_⟩
  nlinarith [mul_nonneg (sq_nonneg (post p x - 1/2)) hs]

theorem delta_lower (hd : 0 ≤ d) (hp : d ≤ p) (hq : p ≤ 1-d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : d^2/4 * s ≤ delta p s := by
  have h : p ∈ Set.Icc (0:ℝ) 1 := ⟨hd.trans hp,by linarith⟩
  have he : Z p s ≤ 4 := by
    unfold Z
    nlinarith [h.2,mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr hs.2).trans (show exp 1 ≤ 4 by rw [show (1:ℝ)=1/2+1/2 by norm_num,exp_add]; nlinarith [exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1:ℝ)/2 < 1), exp_pos (1/2)])) h.1]
  rw [delta,post,le_sub_iff_add_le,le_div_iff₀ (Zpos h s)]
  have ha := mul_le_mul (mul_le_mul hp (show d ≤ 1-p by linarith) hd h.1)
    (show s ≤ exp s-1 by linarith [add_one_le_exp s]) hs.1
    (mul_nonneg h.1 (sub_nonneg.mpr h.2))
  have hb := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg d) hs.1)
  unfold Z at *
  linarith

theorem cross_coin (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∑ b : Bool, coin p b * (LR p s b * LR p t b)) ≤ exp (s*t/4) := by
  have hh : (∑ b : Bool, coin p b * (LR p s b * LR p t b)) =
      Z p (s+t)/(Z p s * Z p t) := by
    simp only [Fintype.sum_bool,coin,LR,Bool.false_eq_true,↓reduceIte]
    rw [div_eq_mul_inv (Z p _),mul_inv]; unfold Z; rw [exp_add]; ring
  rw [hh,div_le_iff₀ (mul_pos (Zpos hp s) (Zpos hp t))]
  let f (v : ℝ) := log (Z p (v+t)) - log (Z p v)
  have df (v : ℝ) : HasDerivAt f (post (post p v) t - post p v) v := by
    have he : post (post p v) t = post p (v+t) := by
      unfold post
      rw [div_mul_eq_mul_div,div_right_comm]
      have hv := (Zpos hp v).ne'
      have hq := (Zpos (post_mem hp v) t).ne'
      have hvt := (Zpos hp (v+t)).ne'
      unfold post at hq
      field_simp
      simp only [show Z (p*exp v/Z p v) t = 1-p*exp v/Z p v+p*exp v/Z p v*exp t from rfl]; field_simp; unfold Z; rw [exp_add]; ring
    rw [he]
    simpa [post, f, Pi.sub_def, Function.comp_def] using ((((dZ p (v+t)).log (Zpos hp _).ne').comp v
      ((hasDerivAt_id' v).add_const t)).sub ((dZ p v).log (Zpos hp v).ne'))
  rcases hs.eq_or_lt with h|h
  · simp [← h,Z]
  obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  have h1 := (delta_bounds (post_mem hp v) ht).2
  unfold delta at h1
  rw [hv,sub_zero,div_le_iff₀ h] at h1
  dsimp only [f] at h1
  rw [zero_add,show Z p 0 = 1 by simp [Z],log_one] at h1
  rw [← log_le_log_iff (Zpos hp _) (mul_pos (exp_pos _) (mul_pos (Zpos hp _) (Zpos hp _))),
    log_mul (exp_pos _).ne' (mul_pos (Zpos hp _) (Zpos hp _)).ne',log_exp,
    log_mul (Zpos hp _).ne' (Zpos hp _).ne']
  linarith

end Mimics.Cuts
