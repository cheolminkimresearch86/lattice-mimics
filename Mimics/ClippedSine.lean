module

public import Mimics.Variation

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Mimics.Quad Mimics.Cycle

def chord (M : ℕ) (y : ℝ) := (M:ℝ)/π * sn M y
def clipLog (N M : ℕ) (y : ℝ) := log (max (1/(8*(N:ℝ))) (chord M y))

theorem clip_cont (hN : 0 < N) (M : ℕ) : Continuous (clipLog N M) := by
  unfold clipLog chord sn angle
  exact Continuous.log (by fun_prop) (fun _ => (lt_max_of_lt_left (by positivity)).ne')

theorem clip_period (hm : 0 < M) (N : ℕ) : Function.Periodic (clipLog N M) (M:ℝ) := by
  intro y;rw [clipLog,clipLog,chord,chord,sn_period hm]

theorem clip_even (N M : ℕ) (y : ℝ) : clipLog N M (-y) = clipLog N M y := by
  rw [clipLog,clipLog,chord,chord,sn_neg]

theorem clip_size (hN : (8:ℝ) ≤ N) (y : ℝ) :
    |clipLog N (N^7) y| ≤ 7*log N := by
  have hp : (0:ℝ) < N := by linarith
  have he : (1:ℝ) ≤ (N:ℝ)^7 := one_le_pow₀ (by linarith)
  have hb : (1:ℝ)/(8*N) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hl : log 8 ≤ log N := log_le_log (by norm_num) hN
  unfold clipLog
  rw [abs_le]
  constructor
  · apply le_trans _ (log_le_log (by positivity) (le_max_left _ _))
    rw [one_div,log_inv,log_mul (by norm_num) hp.ne']
    linarith [log_nonneg (by linarith : (1:ℝ) ≤ N)]
  · have ht : chord (N^7) y ≤ (N:ℝ)^7 := by
      rw [chord,Nat.cast_pow]
      apply (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      exact div_le_self (by positivity) (by linarith [pi_gt_three])
    have hh := log_le_log (lt_max_of_lt_left (by positivity))
      (max_le (hb.trans he) ht)
    rw [log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh

theorem clip_mono (hN : 0 < N) (hm : 0 < M) :
    MonotoneOn (clipLog N M) (Set.Icc 0 ((M:ℝ)/2)) := by
  have ha (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) ((M:ℝ)/2)) :
      angle M x ∈ Set.Icc (0:ℝ) (π/2) := by
    obtain ⟨hx,hu⟩ := hx
    rw [angle]
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
      (by linarith [mul_le_mul_of_nonneg_left hu pi_pos.le])⟩
  intro x hx y hy he
  have h1 := ha x hx
  have h2 := ha y hy
  have hs : sin (angle M x) ≤ sin (angle M y) :=
    strictMonoOn_sin.monotoneOn ⟨by linarith [h1.1,pi_pos],h1.2⟩
      ⟨by linarith [h2.1,pi_pos],h2.2⟩ (by unfold angle;gcongr)
  refine log_le_log (lt_max_of_lt_left (by positivity)) (max_le_max le_rfl ?_)
  unfold chord sn
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith [h1.2,pi_pos]))]
  exact mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _)) (by positivity)

end Mimics.Endpoint
