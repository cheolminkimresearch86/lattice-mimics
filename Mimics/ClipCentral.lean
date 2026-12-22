module

public import Mimics.SpikeArea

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

def shiftLog (M : ℕ) (x : ℝ) := log (sinc (angle M x))

theorem clip_base (hm : 0 < M) (hx : |x| ≤ M/2) :
    1/2 ≤ sinc (angle M x) ∧ |shiftLog M x| ≤ 1 := by
  have hs : 1/2 ≤ sinc (angle M x) := by
    apply sinc_half
    rw [angle,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by positivity : (0:ℝ)<M),
      div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have hh := log_le_log (by norm_num) hs
  rw [one_div,log_inv] at hh
  exact ⟨hs,abs_le.mpr ⟨by unfold shiftLog;linarith [Cuts.log_two],
    (log_nonpos (by linarith) (sinc_le_one _)).trans zero_le_one⟩⟩

theorem clip_shift (hN : (16:ℝ) ≤ N) (he : M=N^7) (hx : |x| ≤ M/2)
    (hz : |z| ≤ (N:ℝ)^4) :
    1/4 ≤ sinc (angle M (x-z)) ∧
      |shiftLog M (x-z)-shiftLog M x| ≤ 16/(N:ℝ) := by
  have hn : (1:ℝ) ≤ N := by linarith
  have hn' : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hm : 0 < M := by rw [he];positivity
  have h1 := (clip_base hm hx).1
  have hw := sinc_lip (angle M (x-z)) (angle M x)
  rw [show angle M (x-z)-angle M x = -(π*z/M) by unfold angle;ring,abs_neg,
    abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by positivity : (0:ℝ) < M)] at hw
  have hs : π*|z|/(M:ℝ) ≤ 4/N := by
    rw [he,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 4*(N:ℝ)^4*N := by gcongr;exact pi_lt_four.le
      _ = 4*(N:ℝ)^5 := by ring
      _ ≤ _ := by gcongr;norm_num
  have h2 : 1/4 ≤ sinc (angle M (x-z)) := by
    have ht : (4:ℝ)/N ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [(abs_le.mp hw).1]
  have hl := Quad.log_shift (by norm_num) h2 (by linarith : 1/4 ≤ sinc (angle M x)) (hw.trans hs)
  refine ⟨h2,hl.trans ?_⟩
  exact (log_le_sub_one_of_pos (by positivity)).trans (by apply le_of_eq;ring)

theorem clip_near (hN : (16:ℝ) ≤ N) (he : M=N^7) (hx : |x| ≤ M/2)
    (hz : |z| ≤ (N:ℝ)^4) (hy : x-z ≠ 0) :
    |clipLog N M (x-z)-log |x-z|-shiftLog M x| ≤
      16/(N:ℝ) + spike (1/(2*N)) (x-z) := by
  have hn : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hm : 0 < M := by rw [he];positivity
  obtain ⟨hs,hv⟩ := clip_shift hN he hx hz
  have hp : 0 < sinc (angle M (x-z)) := by linarith
  have hd : 0 < chord M (x-z) := by
    rw [chord_identity hm,abs_of_pos hp]; exact mul_pos (abs_pos.mpr hy) hp
  have hl : log (chord M (x-z)) = log |x-z| + shiftLog M (x-z) := by
    rw [chord_identity hm,abs_of_pos hp,log_mul (abs_pos.mpr hy).ne' hp.ne'];rfl
  have hl' := log_le_log hd (le_max_right (1/(8*(N:ℝ))) _)
  rw [hl] at hl'
  have ht : clipLog N M (x-z) ≤ log |x-z| + shiftLog M (x-z) + spike (1/(2*N)) (x-z) := by
    unfold clipLog
    rcases le_total (1/(8*(N:ℝ))) (chord M (x-z)) with h|h
    · rw [max_eq_right h,hl];exact le_add_of_nonneg_right (spike_nn (by positivity) hy)
    rw [max_eq_left h,spike_value (by positivity) hy,shiftLog]
    have hh := log_le_log (by positivity : (0:ℝ) < 1/(8*N))
      (show (1:ℝ)/(8*N) ≤ 1/(2*N)*sinc (angle M (x-z)) by
        calc
          _ = 1/(2*(N:ℝ)) * (1/4) := by ring
          _ ≤ _ := by gcongr)
    rw [log_mul (by positivity) hp.ne'] at hh
    linarith [le_max_right 0 (log (1/(2*(N:ℝ)))-log |x-z|)]
  unfold clipLog at *
  rw [abs_le];constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,
    spike_nn (by positivity : (0:ℝ)<1/(2*N)) hy]

end Mimics.Endpoint
