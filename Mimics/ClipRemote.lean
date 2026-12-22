module

public import Mimics.ClipCentral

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

theorem large_log (hN : (16:ℝ) ≤ N) : 1 ≤ log N := by
  have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [one_div,log_inv] at h1
  have h2 := log_le_log (by norm_num : (0:ℝ)<2*2) (show (2:ℝ)*2 ≤ N by linarith)
  rw [log_mul (by norm_num) (by norm_num)] at h2
  linarith

theorem wide_period (hN : (16:ℝ) ≤ N) (he : M=N^7) :
    6*(N:ℝ) ≤ (N:ℝ)^4 ∧ (N:ℝ)^4 < (M:ℝ)/2 := by
  rw [he,Nat.cast_pow]
  have hn : (1:ℝ) ≤ N := by linarith
  have h : (N:ℝ)^2 ≤ (N:ℝ)^4 := by gcongr;norm_num
  have hu : (N:ℝ)^5 ≤ (N:ℝ)^7 := by gcongr;norm_num
  exact ⟨by nlinarith,by nlinarith [mul_le_mul_of_nonneg_left hN (show (0:ℝ) ≤ (N:ℝ)^4 by positivity),
    show (0:ℝ) < (N:ℝ)^4 from pow_pos (by linarith) _]⟩

def clipJ (N M : ℕ) (x : ℝ) :=
  (Set.Ioc (-(M/2:ℝ)) (M/2)).indicator (fun z => clipLog N M (x-z))

theorem remote_log (hN : (16:ℝ) ≤ N) (he : M=N^7) (hx : |x| ≤ M/2)
    (hz : (N:ℝ)^4 < |z|) (hy : x-z ≠ 0) :
    |clipJ N M x z-log |x-z|-shiftLog M x| ≤
      20*log N * |z|^(1/2:ℝ) + spike 1 (x-z) := by
  have hn : (0:ℝ) < N := by linarith
  have hm : 0 < M := by rw [he];exact pow_pos (Nat.cast_pos (α:=ℝ) |>.mp hn) _
  have h1 := large_log hN
  have h2 := (clip_base hm hx).2
  have h3 : |clipJ N M x z| ≤ 7*log N := by
    unfold clipJ
    rw [Set.indicator]
    split
    · rw [he];apply clip_size (by linarith)
    simp only [abs_zero];linarith
  have hu : 1 ≤ |z| := by linarith [(wide_period hN he).1]
  have ha : 1 ≤ |z|^(1/2:ℝ) := one_le_rpow hu (by norm_num)
  have hb := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ log N)
  have hc := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |z|^(1/2:ℝ))
  have h4 : log |x-z| ≤ 8*log N+2*|z|^(1/2:ℝ) := by
    have hz1 := log_le_rpow_div (abs_nonneg z) (by norm_num : (0:ℝ)<1/2)
    have h : |x-z| ≤ 2*(N:ℝ)^7*|z| := by
      rw [he,Nat.cast_pow] at hx
      have hh : (1:ℝ) ≤ (N:ℝ)^7 := one_le_pow₀ (by linarith)
      apply (abs_sub _ _).trans
      nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ (N:ℝ)^7),
        mul_le_mul_of_nonneg_right hh (abs_nonneg z)]
    have hl := log_le_log (abs_pos.mpr hy) h
    rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) (by positivity),log_pow,
      Nat.cast_ofNat] at hl
    linarith [Cuts.log_two]
  rw [spike_value one_pos hy,log_one,abs_le]
  constructor <;> linarith [abs_le.mp h2,abs_le.mp h3,le_max_right 0 (0-log |x-z|),
    le_max_left 0 (0-log |x-z|)]

theorem tail_transfer (hz : 0 < z) :
    z^(1/2:ℝ)/z^2 = z^(-(3/2):ℝ) := by
  rw [show (-(3/2):ℝ) = 1/2 - (↑(2:ℕ):ℝ) by norm_num,Real.rpow_sub hz,Real.rpow_natCast]

end Mimics.Endpoint
