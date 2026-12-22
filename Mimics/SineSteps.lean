module

public import Mimics.BlockField

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {M n m : ℕ}
def chordL (M n : ℕ) := 2 * sin (angle M n)
def diff (M n : ℕ) := log (chordL M (n+1)) - log (chordL M n)
theorem length_pos (hn : 0 < n) (hm : n < M) : 0 < chordL M n := by
  have h : (n:ℝ) < M := by exact_mod_cast hm
  have hp : (0:ℝ) < M := lt_trans (by positivity) h
  exact mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by unfold angle; positivity)
    ((div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left h pi_pos)))

theorem step_rel (M n : ℕ) :
    chordL M (n+1) = 2*cos (angle M 1)*chordL M n - chordL M (n-1) ∨ n = 0 := by
  by_cases hn : n=0
  · exact Or.inr hn
  left
  have e : angle M ↑(n-1:ℕ) = angle M n - angle M 1 := by
    unfold angle;rw [Nat.cast_sub (by omega : 1 ≤ n)];push_cast;ring
  have e' : angle M ↑(n+1) = angle M n + angle M 1 := by unfold angle;push_cast;ring
  unfold chordL
  rw [e,e',sin_sub,sin_add];ring

theorem chord_step (hn : 0 < n) (hm : n+1 < M) :
    chordL M (n+1)*(n:ℝ) ≤ chordL M n*(n+1:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := (step_rel M (n+1)).resolve_right (by omega)
    simp only [Nat.add_sub_cancel] at hs
    have hw : chordL M (n+1) * (n:ℝ) ≤ chordL M n * (n+1:ℝ) := by
      by_cases h : n = 0
      · simp [h,chordL,angle]
      exact ih (by omega) (by omega)
    have ht := mul_le_mul_of_nonneg_right (cos_le_one (angle M 1))
      (length_pos hn (show n+1 < M by omega)).le
    rw [Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show chordL M (n+1+1) ≤
        2*chordL M (n+1)-chordL M n by linarith) (show 0≤(n:ℝ)+1 by positivity)]

theorem diff_le (hn : 0 < n) (hm : n+1 < M) : diff M n ≤ 1/(n:ℝ) := by
  have h := length_pos hn (show n < M by omega)
  have h' := length_pos (by omega) hm
  rw [diff,← log_div h'.ne' h.ne']
  apply (log_le_sub_one_of_pos (div_pos h' h)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ h]
  have he : (1/(n:ℝ)+1)*chordL M n = chordL M n*(n+1:ℝ)/n := by field_simp;ring
  rw [he,le_div_iff₀ (by positivity)]
  exact chord_step hn hm

theorem diff_drop (hn : 0 < n) (hm : n+2 < M) : diff M (n+1) < diff M n := by
  have h := length_pos hn (show n < M by omega)
  have ha := length_pos (by omega) (show n+1 < M by omega)
  have hb := length_pos (by omega) hm
  have hh : chordL M (n+1+1)*chordL M n < chordL M (n+1)*chordL M (n+1) := by
    let x := angle M (n+1:ℕ)
    let y := angle M 1
    have h1 : angle M (n+1+1:ℕ) = x + y := by unfold x y angle; push_cast;ring
    have h2 : angle M n = x - y := by unfold x y angle; push_cast;ring
    have hp : 0 < sin y := by
      have := length_pos (by decide : 0 < 1) (show 1 < M by omega)
      simpa [chordL,y] using this
    have he : sin (x+y)*sin (x-y) = sin x*sin x - sin y^2 := by
      rw [sin_add,sin_sub]; ring_nf
      nlinarith [congrArg (fun z => z * sin x^2) (sin_sq_add_cos_sq y),
        congrArg (fun z => z * sin y^2) (sin_sq_add_cos_sq x)]
    unfold chordL
    rw [h1,h2]
    change 2*sin (x+y)*(2*sin (x-y)) < 2*sin x*(2*sin x)
    nlinarith
  unfold diff
  rw [← log_div hb.ne' ha.ne',← log_div ha.ne' h.ne']
  exact log_lt_log (div_pos hb ha) ((div_lt_div_iff₀ ha h).mpr hh)

theorem diff_anti (hn : 0 < n) (h : n ≤ m) (hm : m+1 < M) : diff M m ≤ diff M n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (diff_drop (by omega) hm).le.trans (ih (by omega))

theorem chord_mono (hn : 0 < n) (hm : 2*(n+1) ≤ M) : 0 ≤ diff M n := by
  have hp : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have he : angle M (n+1:ℕ) ≤ π/2 := by
    unfold angle
    rw [div_le_iff₀ hp]
    have : 2*((n+1:ℕ):ℝ) ≤ M := by exact_mod_cast hm
    nlinarith [pi_pos]
  have ht : angle M n ≤ angle M (n+1:ℕ) := by
    unfold angle;gcongr;omega
  exact sub_nonneg.mpr (log_le_log (length_pos hn (by omega : n < M))
    (mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
      (by have : 0 ≤ angle M n := by unfold angle; positivity
          linarith [pi_pos]) he ht) two_pos.le))

end Mimics.Cuts
