module

public import Mimics.CutVariation
public import Mimics.GoodTail

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Cover Parity Scalar Frequency
variable {M D L a l r : ℕ}
theorem full_rank (hm : 0 < M) (hl : L ≤ M) : Thin.dist M L L = prob M L := by
  have h := Quad.grid_fixed hm hl
  funext T
  rw [Thin.dist,Thin.subsample_weight h]
  split
  next he =>
    rw [Nat.choose_self,Nat.cast_one,div_one,sum_eq_single T]
    · intro S hs hn
      by_contra hz
      exact hn (eq_of_subset_of_card_le (mem_filter.mp hs).2 ((h.rank S hz).trans he.symm).le).symm
    · simp
  next he => exact (by by_contra hn; exact he (h.rank _ (Ne.symm hn)))

theorem prob_law (hm : 0 < M) (hl : L ≤ M) : Law (prob M L) :=
  ⟨(Quad.grid_fixed hm hl).nn,(Quad.grid_fixed hm hl).norm⟩

def rate (M L : ℕ) := cyclic M L L / M

def A (a D : ℕ) (T : Finset (Fin M)) (j : ℕ) :=
  Quad.edges T (a+j) (D-j) - Quad.edges T (a+(j+1)) (D-(j+1))

theorem arc_cat (T : Finset (Fin M)) (a m n : ℕ) :
    arc T a (m+n) = arc T a m ++ arc T (a+m) n := by
  induction m generalizing a with
  | zero => simp [arc_nil]
  | succ m ih =>
    rw [Nat.succ_add,arc_cons,arc_cons T a m,ih,show a+m.succ=a+1+m by omega]
    split <;> rfl

theorem join (x : Option Bool) (u v : List Bool) :
    steps x none u + line v ≤ steps x none (u++v) ∧
    steps x none (u++v) ≤ steps x none u + line v + 1 := by
  induction u generalizing x with
  | nil =>
    cases v with
    | nil => simp [line,steps_nil,edge]
    | cons b v => cases x <;> simp [steps_nil,line,steps_cons,edge]; split <;> omega
  | cons b u ih =>
    have := ih (some b)
    simp only [List.cons_append,steps_cons]
    omega

def dot (D : ℕ) (w f : ℕ → ℝ) := ∑ j ∈ range D, w j*f j

theorem dot_box (f : ℕ → ℝ) (hr : r ≤ D) :
    dot D (box l r) f = ∑ j ∈ Ico l r, f j := by
  simp only [dot,box,ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1; ext; simp; omega

theorem A_interval (T : Finset (Fin M)) (a : ℕ) (hlr : l < r) (hr : r ≤ D) :
    dot D (box l r) (A a D T) - Quad.edges T (a+l) (r-l) ∈ Set.Icc (0:ℝ) 1 := by
  let F (j : ℕ) := Quad.edges T (a+j) (D-j)
  have e : dot D (box l r) (A a D T) = F l - F r := by
    rw [dot_box _ hr]
    change (∑ j ∈ Ico l r, (F j - F (j+1))) = _
    rw [sum_Ico_eq_sub _ hlr.le,sum_range_sub',sum_range_sub']
    ring
  have he : arc T (a+l) (D-l) = arc T (a+l) (r-l) ++ arc T (a+r) (D-r) := by
    simpa only [show r-l+(D-r)=D-l by omega,show a+l+(r-l)=a+r by omega]
      using arc_cat T (a+l) (r-l) (D-r)
  rw [e]
  unfold F Quad.edges
  rw [he]
  have h := join none (arc T (a+l) (r-l)) (arc T (a+r) (D-r))
  change line _ + line _ ≤ line _ ∧ line _ ≤ line _ + line _ + 1 at h
  obtain ⟨h1,h2⟩ := h
  have h3 := Nat.cast_le (α := ℝ) |>.mpr h1
  have h4 := Nat.cast_le (α := ℝ) |>.mpr h2
  push_cast at h3 h4
  constructor <;> linarith

theorem mean_interval (hm : 0 < M) (he : M%2 = 0) (hl : L ≤ M) (a n : ℕ) :
    (n:ℝ) * rate M L - E (prob M L) (fun T => Quad.edges T a n) ∈ Set.Icc (0:ℝ) 1 := by
  have ht := Quad.half_mean hm he hl (le_refl L) a n
  unfold Quad.avg at ht
  rw [full_rank hm hl, mul_div_assoc] at ht
  let g := fun T : Finset (Fin M) => (tally (mark T) a n : ℝ) - Quad.edges T a n
  have hg (T : Finset (Fin M)) : g T ∈ Set.Icc (0:ℝ) 1 := by
    have h := arc_marks T a n
    have h1 : (line (arc T a n):ℝ) ≤ tally (mark T) a n := by exact_mod_cast h.1
    have h2 : (tally (mark T) a n : ℝ) ≤ line (arc T a n) + 1 := by
      exact_mod_cast (show tally (mark T) a n ≤ line (arc T a n) + 1 by omega)
    unfold g Quad.edges
    constructor <;> linarith
  have hw := prob_law hm hl
  have hx : E (prob M L) g ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact (constE hw 0).symm.le.trans (monoE hw (fun T => (hg T).1))
    · exact (monoE hw (g:=fun _ => 1) (fun T => (hg T).2)).trans (constE hw 1).le
  unfold g at hx
  rw [subE,E,ht] at hx
  exact hx

end Mimics.Cuts
