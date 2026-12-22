module

public import Mimics.BulkSignal

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {N M L n : ℕ} {H p c : ℝ}
/-- The leftmost index of the length-l interval starting at inward distance r. -/
def idx (n : ℕ) (side : Bool) (r l : ℕ) := if side then len n - (r+l) else r
def mass (f : ℕ → ℝ) (r l : ℕ) := ∑ j ∈ Ico r (r+l), f j
def Gain (N n : ℕ) (H c : ℝ) (b : ℕ → ℝ) :=
  (∀ j, 0 ≤ b j ∧ b j ≤ profile N n H j) ∧
  c*H*√N ≤ mass b (n-n/2) n ∧
  ∀ r : ℕ, √(N:ℝ) ≤ r → 4*r ≤ N → ∀ side,
    c * √(r:ℝ) ≤ mass b (idx n side r r) r

theorem ring_profile (hn : Large N n H) {r j : ℕ} (hr : 0 < r)
    (side : Bool) (hj : j ∈ Ico (idx n side r r) (idx n side r r+r)) :
    1/(4*√(r:ℝ)) ≤ profile N n H j := by
  have hm : depth n j+1 ≤ 4*r := by
    rw [mem_Ico] at hj
    unfold idx len at hj;unfold depth;cases side <;> simp at hj <;> omega
  have hs : √((depth n j : ℝ)+1) ≤ 2*√(r:ℝ) := by
    have := sqrt_le_sqrt (show (depth n j : ℝ)+1 ≤ 4*r by exact_mod_cast hm)
    rwa [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by
      simpa only [show (2:ℝ)^2=4 by norm_num] using sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at this
  apply le_add_of_nonneg_of_le (div_nonneg (by linarith [hn.pos]) (sqrt_nonneg _))
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem gain_of_rich {h : Size N M} {hl : L ≤ M} (hp : 0 < p) (hn : Large N n H)
    (hs : 16 ≤ √(N:ℝ)) {z : Scene M (Cand N)} (hz : Rich h hl p z c) (hc : 0 < c) :
    Gain N n H (c*p^2/256) (signal h hl n H p z) := by
  have hh : 0 < H := by linarith [hn.pos]
  have hN : 0 < √(N:ℝ) := by linarith
  have hl' : √(N:ℝ) ≤ (n:ℝ) := by
    have ht : (N:ℝ) ≤ n := by exact_mod_cast hn.lower
    nlinarith [sq_sqrt (Nat.cast_nonneg N)]
  have hi (j : ℕ) (hj : √(N:ℝ) ≤ j) : 16 ≤ j :=
    by exact_mod_cast (hs.trans hj)
  refine ⟨signal_bounds h hl n H p hn z,?_,?_⟩
  · apply le_trans _ (lower_signal h hl n H p hp hn hz hc (r:=n-n/2) (by unfold len;omega)
      hl' (hi n hl') (show 0 ≤ H/√(N:ℝ) by positivity)
      (fun j _ => le_add_of_nonneg_right (by positivity)))
    rw [← mul_div_assoc,le_div_iff₀ hN]
    have hm : √(N:ℝ)^2 ≤ 4*(n:ℝ) := by
      rw [sq_sqrt (Nat.cast_nonneg N)]
      have : (N:ℝ) ≤ n := by exact_mod_cast hn.lower
      linarith [Nat.cast_nonneg (α:=ℝ) N]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0≤c*p^2*H by positivity)]
  · intro r hr hq side
    have hv := hi r hr
    have ht : idx n side r r + r ≤ len n := by
      have := hn.lower;unfold idx len;split <;> omega
    apply le_trans _ (lower_signal h hl n H p hp hn hz hc ht hr hv
      (show 0 ≤ 1/(4*√(r:ℝ)) by positivity) (fun j => ring_profile hn (r:=r) (by omega) side (j:=j)))
    have hu := hN.trans_le hr
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [congrArg (fun t => c*p^2*t) (sq_sqrt (Nat.cast_nonneg r))]

end Mimics.Cuts
