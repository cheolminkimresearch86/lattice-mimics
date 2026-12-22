module

public import Mimics.TiltCoupling
public import Mimics.Chord

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {p s z : ι → ℝ}

theorem mgf_coin {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) (v : ℝ) :
    E (coin a) (fun b => exp (v*(bit b-a))) ≤ exp (v^2/8) := by
  have h1 := Bounds.endpoint_mgf (show (0:ℝ)<1 from zero_lt_one) h v
  simp at h1
  simp only [E,Fintype.sum_bool,coin,bit,Bool.false_eq_true,↓reduceIte]
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-(v*a))).le
  rw [← exp_add] at h2
  convert h2 using 1
  · rw [mul_sub,mul_sub,sub_eq_add_neg (v*1),sub_eq_add_neg (v*0),exp_add,exp_add]; simp; ring
  · congr 1; ring

def noise (p z : ι → ℝ) (x : ι → Bool) := ∑ i, z i * (bit (x i) - p i)
theorem mgf_noise (hp : Prob p) (z : ι → ℝ) (v : ℝ) :
    E (trials p) (fun x => exp (v*noise p z x)) ≤ exp (v^2 * (∑ i, z i^2)/8) := by
  simp only [trials,noise,mul_sum,← mul_assoc,exp_sum]
  rw [tensor_E _ (fun i b => exp (v*z i*(bit b-p i))),sum_div,exp_sum]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun b _ =>
    mul_nonneg ((coin_law (hp i)).nn b) (exp_pos _).le) fun i _ => ?_
  simpa only [mul_pow] using mgf_coin (hp i) (v*z i)

theorem mgf_bound {w f : α → ℝ} (hw : Law w) {d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    (hm : ∀ v, E w (fun x => exp (v*f x)) ≤ exp (v^2*d/2)) :
    Pr w (fun x => u < |f x|) ≤ 2*exp (-(u^2)/(2*d)) := by
  let v := u/d
  have hv : 0 ≤ v := div_nonneg hu hd.le
  have hh : Pr w (fun x => u < |f x|)*exp (v*u) ≤
      E w (fun x => exp (v*f x)) + E w (fun x => exp (-v*f x)) := by
    unfold Pr E
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw.nn _)
    dsimp only
    split
    next h =>
      rw [one_mul]
      rcases lt_abs.mp h with h|h
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hv)) (exp_pos _).le
      · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
    next => rw [zero_mul]; positivity
  apply (mul_le_mul_iff_left₀ (exp_pos (v*u))).mp
  refine hh.trans ((add_le_add (hm v) (hm (-v))).trans ?_)
  rw [neg_sq,← two_mul,mul_assoc,← exp_add]
  exact le_of_eq (by unfold v; congr 2; field_simp; ring)

theorem flip_tail (hp : Prob p) (hs : ∀ i, 0 ≤ s i) {d u : ℝ}
    (hd : 0 < d) (hz : (∑ i, z i^2) ≤ 2*d) (hu : 0 ≤ u) :
    Pr (coupled p s) (fun x => u*√d/2 <
      |noise (fun i => delta (p i) (s i)) z (flipUp ∘ x)|) ≤ 2*exp (-(u^2)/4) := by
  let r := fun i => delta (p i) (s i)
  have hr : Prob r := by
    intro i
    refine ⟨(delta_bounds (hp i) (hs i)).1,?_⟩
    unfold r delta
    linarith [(hp i).1,(post_mem (hp i) (s i)).2]
  let F := fun x => if u*√d/2 < |noise r z x| then (1:ℝ) else 0
  change E _ (fun x => F (flipUp ∘ x)) ≤ _
  rw [flips p s F]
  have hm (v : ℝ) : E (trials r) (fun x => exp (v*noise r z x)) ≤ exp (v^2*(d/2)/2) :=
    (mgf_noise hr z v).trans (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg v)]))
  have hh := mgf_bound (trials_law hr) (half_pos hd) (show 0 ≤ u*√d/2 by positivity) hm
  rwa [show -((u*√d/2)^2)/(2*(d/2)) = -(u^2)/4 by
    rw [div_pow,mul_pow,sq_sqrt hd.le]; field_simp; ring] at hh

end Mimics.Cuts
