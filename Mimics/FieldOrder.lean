module

public import Mimics.SineSteps
public import Mimics.CycleMixture

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {ι : Type} {M : ℕ} (G : Blocks ι M)
theorem kernel_dist {i k : Fin M} (h : i.val < k.val) :
    kernel i k = log (chordL M (k.val-i.val)) := by
  have hn := length_pos (show 0 < k.val-i.val by omega) (by omega : k.val-i.val<M)
  rw [symmK,kernel,Quad.chord,← Nat.cast_sub h.le]
  unfold chordL at *
  rw [abs_of_pos (by linarith : 0 < sin (angle M ↑(k.val-i.val)))]
theorem Lv (i : ι) : (left G i).val = G.pos i + 1 := rfl
theorem Rv (i : ι) : (right G i).val = G.pos i + 2 := rfl

def grad (i : ι) (k : Fin M) := if k=left G i ∨ k=right G i then 0 else slope G i k

theorem ahead (i : ι) (k : Fin M) (h : G.pos i+2 < k.val) :
    slope G i k = diff M (k.val-(G.pos i+2)) := by
  rw [slope,kernel_dist (show (left G i).val < k.val by rw [Lv];omega),
    kernel_dist (show (right G i).val < k.val by rw [Rv];omega),Lv,Rv,diff,
    show k.val-(G.pos i+1)=k.val-(G.pos i+2)+1 by omega]
theorem behind (i : ι) (k : Fin M) (h : k.val < G.pos i+1) :
    slope G i k = -diff M (G.pos i+1-k.val) := by
  rw [slope,symmK (left G i),symmK (right G i),
    kernel_dist (show k.val < (left G i).val by rw [Lv];omega),
    kernel_dist (show k.val < (right G i).val by rw [Rv];omega),Lv,Rv,diff,
    show G.pos i+2-k.val=G.pos i+1-k.val+1 by omega,neg_sub]

theorem mixed_dist (i j : ι) (h : G.pos i+4 < G.pos j) :
    mixed G i j = diff M (G.pos j-G.pos i-1) - diff M (G.pos j-G.pos i) := by
  rw [mixed,ahead G i _ (by rw [Lv];omega),ahead G i _ (by rw [Rv];omega),Lv,Rv,
    show G.pos j+1-(G.pos i+2)=G.pos j-G.pos i-1 by omega,
    show G.pos j+2-(G.pos i+2)=G.pos j-G.pos i by omega]
theorem mixed_sym (i j : ι) : mixed G i j = mixed G j i := by
  unfold mixed slope
  rw [symmK (left G i) (left G j),symmK (right G i) (left G j),
    symmK (left G i) (right G j),symmK (right G i) (right G j)]
  ring
theorem mixed_pos (i j : ι) (h : G.pos i+4 < G.pos j) : 0 < mixed G i j := by
  rw [mixed_dist G i j h,sub_pos]
  have := G.room j
  simpa only [show G.pos j-G.pos i-1+1=G.pos j-G.pos i by omega] using
    diff_drop (by omega : 0 < G.pos j-G.pos i-1) (by omega : G.pos j-G.pos i-1+2 < M)

theorem interaction (e : Edges ι) : 0 ≤ bondRate G e := by
  obtain ⟨i,j⟩ := e
  rw [bondRate,sub_nonneg,one_le_exp_iff,coupling]
  split
  · exact le_rfl
  next h =>
    rcases G.sep i j h with hi|hi
    · exact (mixed_pos G i j hi).le
    · rw [mixed_sym]; exact (mixed_pos G j i hi).le

theorem grad_left (i : ι) (k : Fin M) (h : k.val < G.pos i+1) :
    grad G i k = -diff M (G.pos i+1-k.val) := by
  have := Lv G i; have := Rv G i
  rw [grad,ite_eq_right (by omega),behind G i k h]
theorem grad_right (i : ι) (k : Fin M) (h : G.pos i+2 < k.val) :
    grad G i k = diff M (k.val-(G.pos i+2)) := by
  have := Lv G i; have := Rv G i
  rw [grad,ite_eq_right (by omega),ahead G i k h]
theorem grad_sum (T : Finset (Fin M)) (hc : Canon G T) {i : ι} (h : Eligible G T i) :
    force G T i = 2*∑ k ∈ T, grad G i k := by
  have hl := hc i h
  have hr : right G i ∈ T := by by_contra hn;exact hl (h.2.2.2.mpr hn)
  have he : ∑ k ∈ T, slope G i k = (∑ k ∈ T, grad G i k) + kernel (left G i) (right G i) := by
    conv_rhs => rhs; rw [← sum_ite_eq_of_mem T (right G i) (kernel (left G i)) hr]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    by_cases hq : k = right G i
    · subst k; simp [slope,diagK,grad]
    · simp [grad,hq,show k≠left G i from fun e => hl (e ▸ hk),Ne.symm hq]
  rw [force,he];ring

end Mimics.Cuts
