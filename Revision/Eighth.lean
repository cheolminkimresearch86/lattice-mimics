module
public import Revision.Separation

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 1300000
variable {N d n : ℕ} {H : ℝ}

def sepRatio (N d : ℕ) : ℝ := max 1 ((N:ℝ)/(d+1:ℝ))
def eighth (N d : ℕ) : ℝ := sepRatio N d ^ ((1:ℝ)/8)

theorem sepRatio_one (N d : ℕ) : 1 ≤ sepRatio N d := le_max_left _ _

theorem exponent_budget (hH : 1 ≤ H) :
    5/4*H^2+√3*H+(1/8)*(2+log 3) ≤ 4*H^2 := by
  have h1 : √3 ≤ 2 := (sqrt_le_iff.mpr (by norm_num))
  nlinarith only [hH,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ H by linarith),sq_nonneg (H-1)]

theorem eighth_profile (hN : 0<N) (hH : 1 ≤ H) (hd : d ≤ N) :
    (5*H^2 + 4*√3*H + (1/2)*∑ j ∈ range (2*N+1), overlap d j) / 4 ≤
      4*H^2 + log (sepRatio N d)/8 := by
  have hp := lt_of_lt_of_le one_pos (sepRatio_one N d)
  have h : ((2*N+1:ℕ):ℝ)/(d+1) ≤ 3*sepRatio N d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ)≤3))
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2*N+1 ≤ 3*N)) (by positivity)
  have ht := log_le_log (by positivity) h
  rw [log_mul (by norm_num) hp.ne'] at ht
  linarith only [ht,exponent_budget hH,sharp_overlap (D:=2*N+1) (d:=d) (by omega)]

end Mimics.Cuts

namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1200000
variable {M N L n m : ℕ} {H : ℝ}
open scoped Classical
theorem window_overlap (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) (he : n ≤ m) (z : Scene M (Cand N)) :
    ∑ i, tiltAt h hl n H p z i * tiltAt h hl m H p z i ≤
      5*H^2 + 4*√3*H + (1/2)*∑ j ∈ range (2*N+1), overlap (m-n) j := by
  have hN : 0 < N := by have := h.large;omega
  have hn1 := hn.lower; have hn2 := hn.upper; have hm2 := hm.upper
  let u := H/√(N:ℝ)
  let g := fun j => cost u (m-n) (depth n j)
  have hu : 0 ≤ u := div_nonneg (by linarith [hn.pos]) (sqrt_nonneg _)
  have hg (j : ℕ) : 0 ≤ g j := cost_nn hu _ _
  let S := univ.filter (inner (grid h) (first N n) (len n))
  have hi (i : Cand N) (hi : i ∈ S) :
      first N n ≤ (grid h).pos i ∧ (grid h).pos i+6 < first N n+len n :=
    (mem_filter.mp hi).2
  have inj : Set.InjOn (loc h n) S := by
    intro i h1 j h2 he'
    have hi' := hi i h1;have hj' := hi j h2
    apply pos_one (grid h);unfold loc at he';omega
  have sub : S.image (loc h n) ⊆ range (len n) := by
    intro j hj;obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    have := hi i hi'
    rw [mem_range];unfold loc;omega
  rw [← div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<4),sum_div]
  let f := fun i => tiltAt h hl n H p z i * tiltAt h hl m H p z i / 4
  have hzero : ∑ i, f i = ∑ i ∈ S, f i := by
    symm;apply sum_subset (subset_univ _)
    intro i _ hg'
    have hh : ¬ inner (grid h) (first N n) (len n) i := by simpa [S] using hg'
    simp only [f,tiltAt,hh,false_and,↓reduceIte,zero_mul,zero_div]
  have hf (i : Cand N) (hi' : i ∈ S) : f i ≤ g (loc h n i)/256 := by
    have h1 := hi i hi'
    have he' : depth m (loc h m i) = depth n (loc h n i)+(m-n) := by
      unfold depth loc;unfold first len at *;omega
    have hx := profile_cost hu (m-n) (depth n (loc h n i))
    have hv := hg (loc h n i)
    unfold f tiltAt
    split_ifs
    · unfold profile; rw [he']
      change _ ≤ cost u (m-n) (depth n (loc h n i))/256
      unfold u at *
      linarith only [hx]
    all_goals simp only [mul_zero,zero_mul,zero_div]; exact div_nonneg hv (by norm_num)
  rw [show (∑ i, tiltAt h hl n H p z i * tiltAt h hl m H p z i / 4) = ∑ i ∈ S, f i from hzero]
  apply (sum_le_sum hf).trans
  rw [← sum_div,← sum_image inj]
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hg j)) (by norm_num)) ?_
  have hf := separated_cost (d:=m-n) hN hn2 hn.pos
  change (∑ j ∈ range (len n), cost (H/√(N:ℝ)) (m-n) (depth n j)) / 256 ≤ _
  linarith only [hf]

theorem mixed_tilt_eighth (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) (he : n ≤ m) (z : Scene M (Cand N)) :
    ∑ i, tiltAt h hl n H p z i * tiltAt h hl m H p z i / 4 ≤
      4*H^2 + log (sepRatio N (m-n))/8 := by
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right (window_overlap h hl p hn hm he z)
    (by norm_num : (0:ℝ) ≤ 4)).trans (eighth_profile ?_ hn.pos ?_)
  · have := h.large;omega
  · have := hn.lower;have := hm.upper;omega


theorem eighth_exp (H : ℝ) (N d : ℕ) :
    exp (4*H^2) * eighth N d = exp (4*H^2 + log (sepRatio N d)/8) := by
  rw [eighth,rpow_def_of_pos (lt_of_lt_of_le one_pos (sepRatio_one _ _)),← exp_add]
  congr 1
  ring

theorem fiber_exponent (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) (z : Scene M (Cand N)) :
    (∑ i, tiltAt h hl n H p z i * tiltAt h hl m H p z i / 4) ≤
    4*H^2 + log (sepRatio N (Cuts.span n m))/8 := by
  rcases le_total n m with he|he
  · rw [Cuts.span,max_eq_right he,min_eq_left he]
    exact mixed_tilt_eighth h hl p hn hm he z
  · rw [Cuts.span,max_eq_left he,min_eq_right he]
    simp_rw [mul_comm (tiltAt h hl n H p z _)]
    exact mixed_tilt_eighth h hl p hm hn he z



/-- M1967, conditional on each fixed scene, before integration. -/
theorem conditional_eighth (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) (z : Scene M (Cand N)) :
    E (trials ((exposure h hl).p z)) (fun x =>
      likelihood ((exposure h hl).p z) (tiltAt h hl n H p z) x *
      likelihood ((exposure h hl).p z) (tiltAt h hl m H p z) x) ≤
      exp (4*H^2)*eighth N (Cuts.span n m) := by
  rw [eighth_exp]
  exact (LR_cross ((exposure h hl).hp z) (fun i => (tilt_range _ _ _ _ _ hn z i).1)
    (fun i => (tilt_range _ _ _ _ _ hm z i).1)).trans
      (exp_le_exp.mpr (fiber_exponent h hl p hn hm z))

theorem integrated_eighth (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) :
    E (base (exposure h hl)) (fun x => risk (exposure h hl) (tiltAt h hl n H p) x *
      risk (exposure h hl) (tiltAt h hl m H p) x) ≤ exp (4*H^2)*eighth N (Cuts.span n m) := by
  rw [base,mixE]
  exact (monoE (exposure h hl).hw
    (g:=fun _ => exp (4*H^2)*eighth N (Cuts.span n m))
    (fun z => conditional_eighth h hl p hn hm z)).trans (constE (exposure h hl).hw _).le
end Mimics.Seven
