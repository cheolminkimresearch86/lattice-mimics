module
public import Mimics.SevenCycle
public import Mimics.OddsRow
public import Mimics.FreeCenters
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1000000
variable {ι : Type} {M : ℕ} (G : Blocks ι M)
def Sparse := (∀ i j, i ≠ j → G.pos i + 256 ≤ G.pos j ∨ G.pos j + 256 ≤ G.pos i) ∧
  ∀ i, 2*(G.pos i+8) ≤ M
theorem at_val (i : ι) (k : ℕ) : (atB G i k).val = G.pos i+k%7 := rfl

theorem circle (i : Fin M) :
    ∑ k, kernel i k = ∑ k : Fin M, log (chordL M k.val) := by
  have : NeZero M := ⟨by have := i.isLt; omega⟩
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun k => ?_)
  change kernel i k = log (chordL M (k-i).val)
  change kernel i k = log (chordL M ((M-i.val+k.val)%M))
  rcases lt_trichotomy i.val k.val with h|h|h
  · rw [kernel_dist h,show (M-i.val+k.val)%M = k.val-i.val by
         rw [show M-i.val+k.val = (k.val-i.val)+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]]
  · rw [Fin.ext h,diagK,show (M-k.val+k.val)%M=0 by rw [show M-k.val+k.val=M by omega,Nat.mod_self]]
    simp [chordL,Cycle.angle]
  · rw [symmK,kernel_dist h,Nat.mod_eq_of_lt (by omega),
       show M-i.val+k.val=M-(i.val-k.val) by omega,reflect_chord (by omega) (by omega)]

theorem slope_zero (i : ι) : ∑ k, slope G i k = 0 := by
  simp only [slope,sum_sub_distrib,sum_add_distrib,circle]
  ring
def tailStep (M u : ℕ) := diff M (u+1) - diff M (u-2)
theorem after (i : ι) (k : Fin M) (h : G.pos i+6 < k.val) :
    slope G i k = tailStep M (k.val-G.pos i-3) := by
  unfold slope left right
  have he (l : ℕ) : kernel (atB G i l) k = log (chordL M (k.val-(G.pos i+l%7))) :=
    kernel_dist (by rw [at_val]; omega)
  simp only [he,tailStep,diff]
  norm_num
  rw [show k.val-G.pos i-3+1+1=k.val-(G.pos i+1) by omega,show k.val-G.pos i-3+1=k.val-(G.pos i+2) by omega,show k.val-G.pos i-3-2+1=k.val-(G.pos i+4) by omega,show k.val-G.pos i-3-2=k.val-(G.pos i+5) by omega];ring
theorem before (i : ι) (k : Fin M) (h : k.val < G.pos i) :
    slope G i k = tailStep M (G.pos i+3-k.val) := by
  unfold slope left right
  have he (l : ℕ) : kernel (atB G i l) k = log (chordL M (G.pos i+l%7-k.val)) := by
    rw [symmK,kernel_dist (by rw [at_val]; omega),at_val]
  simp only [he,tailStep,diff]
  norm_num

  rw [show G.pos i+3-k.val+1+1=G.pos i+5-k.val by omega,show G.pos i+3-k.val+1=G.pos i+4-k.val by omega,show G.pos i+3-k.val-2+1=G.pos i+2-k.val by omega,show G.pos i+3-k.val-2=G.pos i+1-k.val by omega];ring
end Mimics.Seven
