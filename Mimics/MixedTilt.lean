module

public import Mimics.MixedProfile
public import Mimics.OneCut

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {M N L n m : ℕ} {H : ℝ}
open scoped Classical
theorem mixed_tilt (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) (he : n ≤ m) (z : Scene M (Cand N)) :
    ∑ i, tiltAt h hl n H p z i * tiltAt h hl m H p z i / 4 ≤
      2*H^2 + log (ratio N (m-n))/2 := by
  have hN : 0 < N := by have := h.large;omega
  have hn1 := hn.lower; have hn2 := hn.upper; have hm2 := hm.upper
  let u := H/√(N:ℝ)
  let g := fun j => cost u (m-n) (depth n j)
  have hu : 0 ≤ u := div_nonneg (by linarith [hn.pos]) (sqrt_nonneg _)
  have hg (j : ℕ) : 0 ≤ g j := cost_nn hu _ _
  let S := univ.filter (inner (grid h) (first N n) (len n))
  have hi (i : Cand N) (hi : i ∈ S) :
      first N n ≤ (grid h).pos i ∧ (grid h).pos i+4 < first N n+len n :=
    (mem_filter.mp hi).2
  have inj : Set.InjOn (loc h n) S := by
    intro i h1 j h2 he'
    have hi' := hi i h1;have hj' := hi j h2
    apply pos_one (grid h);unfold loc at he';omega
  have sub : S.image (loc h n) ⊆ range (len n) := by
    intro j hj;obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    have := hi i hi'
    rw [mem_range];unfold loc;omega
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
  exact mixed_profile (n:=n) (d:=m-n) hN (by unfold len;omega) hn.pos (by unfold len;omega) (by omega)

def span (n m : ℕ) := max n m - min n m
def weight (N d : ℕ) := exp (log (ratio N d)/2)
theorem mixed_moment (h : Size N M) (hl : L ≤ M) (p : ℝ)
    (hn : Large N n H) (hm : Large N m H) :
    E (base (exposure h hl)) (fun x => risk (exposure h hl) (tiltAt h hl n H p) x *
      risk (exposure h hl) (tiltAt h hl m H p) x) ≤ exp (2*H^2)*weight N (span n m) := by
  unfold weight; rw [← exp_add]
  apply cross_E _ _ _ (fun z i => (tilt_range _ _ _ _ _ hn z i).1)
    (fun z i => (tilt_range _ _ _ _ _ hm z i).1)
  intro z
  rcases le_total n m with he|he
  · rw [span,max_eq_right he,min_eq_left he]
    exact mixed_tilt h hl p hn hm he z
  · rw [span,max_eq_left he,min_eq_right he]
    simp_rw [mul_comm (tiltAt h hl n H p z _)]
    exact mixed_tilt h hl p hm hn he z

end Mimics.Cuts
