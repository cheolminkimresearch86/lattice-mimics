module

public import Mimics.ArcParity
public import Mimics.ScalarModes

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar

variable {M : ℕ} (T : Finset (Fin M))

def roots (m : ℕ → ℕ) (z : ℕ → ℝ) : ℕ → List ℝ :=
  Nat.rec [] (fun n l => l ++ List.replicate (m n) (z n))

theorem roots_empty (m : ℕ → ℕ) (z : ℕ → ℝ) : roots m z 0 = [] := rfl

theorem roots_more (m : ℕ → ℕ) (z : ℕ → ℝ) (n : ℕ) :
    roots m z (n+1) = roots m z n ++ List.replicate (m n) (z n) := rfl

def low := roots (mult T) Nat.cast M
def high := roots (mark T) (fun k => (k:ℝ) - 1/2) M

theorem root_length (m : ℕ → ℕ) (z : ℕ → ℝ) (n : ℕ) :
    (roots m z n).length = tally m 0 n := by
  induction n with
  | zero => simp [roots_empty,tally]
  | succ n ih => rw [roots_more,List.length_append,List.length_replicate,ih,tally_end,zero_add]

theorem high_size : (high T).length = oddCount T := by
  rw [high,root_length,marked_turn]

theorem low_size (he : M%2 = 0) : (low T).length = M - oddCount T := by
  rw [low,root_length]
  have := totals T he
  omega

theorem root_mem (m : ℕ → ℕ) (z : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    x ∈ roots m z n ↔ ∃ k < n, m k ≠ 0 ∧ z k = x := by
  induction n with
  | zero => simp [roots_empty]
  | succ n ih =>
    rw [roots_more,List.mem_append,List.mem_replicate,ih]
    constructor
    · rintro (⟨k,hk,ha,hb⟩|⟨ha,hb⟩)
      · exact ⟨k,by omega,ha,hb⟩
      · exact ⟨n,by omega,ha,hb.symm⟩
    · rintro ⟨k,hk,ha,hb⟩
      obtain rfl|hne := eq_or_ne k n
      · right; exact ⟨ha,hb.symm⟩
      · left; exact ⟨k,by omega,ha,hb⟩

theorem mask_step (m : ℕ → ℕ) (z : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    mask M (roots m z (n+1)) x =
    mask M (roots m z n) x * (factor M (z n) x)^m n := by
  simp [roots_more,mask,List.map_replicate]

theorem mask_vanish {Z : List ℝ} {x : ℝ} (hx : x ∈ Z) : mask M Z x = 0 := by
  induction Z with
  | nil => simp at hx
  | cons z l ih =>
    rw [mask_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · simp [factor,angle]
    · rw [ih h,mul_zero]

theorem low_missing {j : Fin M} (hj : j ∉ T) : (j.val:ℝ) ∈ low T := by
  have hh := (hit_fin T j).not.mpr hj
  rw [low,root_mem]
  exact ⟨j.val,j.isLt,by simp [mult,hh],rfl⟩

theorem low_zero {j : Fin M} (hj : j ∉ T) : mask M (low T) j.val = 0 :=
  mask_vanish (low_missing T hj)

theorem angle_pos {x : ℝ} (h : 0 < x) (hu : x < (M:ℝ)) :
    0 < sin (angle M x) := by
  have hp := h.trans hu
  have hb := angle_small (M:=M) (d:=x) (by rwa [abs_of_pos h])
  exact Real.sin_pos_of_pos_of_lt_pi (by unfold angle; positivity)
    (lt_of_le_of_lt (le_abs_self _) hb)

theorem angle_neg {x : ℝ} (h : x < 0) (hu : -(M:ℝ) < x) :
    sin (angle M x) < 0 := by
  have hh := angle_pos (M:=M) (x := -x) (by linarith) (by linarith)
  simpa [angle,neg_div] using hh

theorem even_sign {n : ℕ} (h : n%2 = 0) : (-1:ℝ)^n = 1 := by
  rw [show n = 2*(n/2) by omega, pow_mul]
  norm_num

end Mimics.Scalar
