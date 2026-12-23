module
public import Mimics.PeriodIntegral
public import Mimics.PeriodMass
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real
namespace Mimics.Endpoint.Seam
open Mimics.Quad Mimics.Cycle
set_option maxHeartbeats 1200000
variable {x y z : ℝ} {M : ℕ}

def circleLog (M : ℕ) (y : ℝ) := log (2 * sn M y)
def truncatedDomain (M : ℕ) (x : ℝ) :=
  (Set.Ioc (-(M/2:ℝ)) (M/2)).indicator (fun z => circleLog M (x-z))
def offset (M : ℕ) (x : ℝ) := log (2*π/M) + shiftLog M x
def remainder (M : ℕ) (x z : ℝ) :=
  truncatedDomain M x z - log |x-z| - offset M x
def peaks (M : ℕ) (x z : ℝ) :=
  spike 1 (x-z) + spike 1 (x+M-z) + spike 1 (x-M-z)

theorem scale_bound (hm : (16:ℝ) ≤ M) : |log (2*π/M)| ≤ log M := by
  have hp : (0:ℝ)<M := by linarith
  rw [log_div (by positivity) hp.ne',abs_le]
  have h := log_nonneg (show 1 ≤ 2*π by linarith [pi_gt_three])
  have hh := log_le_log (by positivity : 0 < 2*π) (by linarith [pi_lt_four] : 2*π ≤ M)
  exact ⟨by linarith,by linarith [large_log hm]⟩

theorem identity (hm : 0 < M) (hy : y ≠ 0) (hs : 0 < sinc (angle M y)) :
    circleLog M y = log |y| + (log (2*π/M) + shiftLog M y) := by
  have he : 2*sn M y = (2*π/M) * (|y| * sinc (angle M y)) := by
    rw [←abs_of_pos hs,←chord_identity hm,chord];field_simp
  rw [circleLog,he,log_mul (by positivity) (by positivity),
      log_mul (by positivity) hs.ne',shiftLog];ring

theorem core (hm : 0 < M) (hx : |x| ≤ M/2) (hz : |z| ≤ M/16) (hy : x-z ≠ 0) :
    |remainder M x z| ≤ 16*|z|/M := by
  have hp : (0:ℝ)<M := by positivity
  have hi : z ∈ Set.Ioc (-(M/2:ℝ)) (M/2) :=
    ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
  have h1 := (clip_base hm hx).1
  have hw := sinc_lip (angle M (x-z)) (angle M x)
  rw [show angle M (x-z)-angle M x = -(π*z/M) by unfold angle;ring,abs_neg,
    abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp] at hw
  have hs : π*|z|/(M:ℝ) ≤ 4*|z|/M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg _)) hp.le
  have h2 : 1/4 ≤ sinc (angle M (x-z)) := by
    have ht : 4*|z|/(M:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
    linarith [(abs_le.mp hw).1]
  have hl := Quad.log_shift (by norm_num) h2 (by linarith : 1/4 ≤ sinc (angle M x)) (hw.trans hs)
  rw [remainder,truncatedDomain,Set.indicator_of_mem hi,identity hm hy (by linarith),offset,
    add_sub_cancel_left,add_sub_add_left_eq_sub]
  exact hl.trans ((log_le_sub_one_of_pos (by positivity)).trans (by exact le_of_eq (by ring)))

theorem log_bound (hm : (16:ℝ) ≤ M) (hy : |y| ≤ M/2) (hne : y ≠ 0) :
    |circleLog M y| ≤ 3*log M + spike 1 y := by
  have hp : 0 < M := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  obtain ⟨h1,h2⟩ := clip_base hp hy
  have hu := log_le_log (abs_pos.mpr hne) (show |y| ≤ M by linarith)
  rw [identity hp hne (by linarith),spike_value one_pos hne,log_one,abs_le]
  constructor <;> linarith [(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp (scale_bound hm)).1,
    (abs_le.mp (scale_bound hm)).2,large_log hm,le_max_right 0 (0-log |y|),le_max_left 0 (0-log |y|)]

theorem all_peaks (hm : (16:ℝ) ≤ M) (hx : |x| ≤ M/2)
    (h : x-z ≠ 0) (h' : x+M-z ≠ 0) (h'' : x-M-z ≠ 0) :
    |truncatedDomain M x z| ≤ 3*log M + peaks M x z := by
  have hp : 0 < M := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have ha := spike_nn one_pos h
  have hb := spike_nn one_pos h'
  have hc := spike_nn one_pos h''
  unfold truncatedDomain peaks
  by_cases hi : z ∈ Set.Ioc (-(M/2:ℝ)) (M/2)
  · rw [Set.indicator_of_mem hi]
    obtain ⟨hl,hr⟩ := hi
    obtain ⟨hxl,hxr⟩ := abs_le.mp hx
    by_cases h1 : x-z < -(M/2:ℝ)
    · have he : circleLog M (x-z) = circleLog M (x+M-z) := by
        rw [circleLog,circleLog,show x+M-z = x-z+M by ring,sn_period hp]
      rw [he]
      linarith only [log_bound hm (abs_le.mpr ⟨by linarith,by linarith⟩) h',ha,hc]
    by_cases h2 : M/2 < x-z
    · have he : circleLog M (x-z) = circleLog M (x-M-z) := by
        rw [circleLog,circleLog,← sn_period hp (x-M-z),show x-M-z+M = x-z by ring]
      rw [he]
      linarith only [log_bound hm (abs_le.mpr ⟨by linarith,by linarith⟩) h'',ha,hb]
    linarith only [log_bound hm (abs_le.mpr ⟨by linarith,by linarith⟩) h,hb,hc]
  · rw [Set.indicator_of_notMem hi,abs_zero]
    linarith [large_log hm]

def weight (M : ℕ) (z : ℝ) := 4*√|z|/√(M:ℝ)
theorem outside_weight (hm : (16:ℝ) ≤ M) (hz : M/16 < |z|) :
    1 ≤ weight M z ∧ (M:ℝ)*weight M z ^2 = 16*|z| := by
  have hp : (0:ℝ)<M := by linarith
  have he : (M:ℝ)*weight M z ^2 = 16*|z| := by
    rw [weight,div_pow,mul_pow,sq_sqrt (abs_nonneg _),sq_sqrt hp.le];field_simp;ring
  have hw : 0 ≤ weight M z := by unfold weight;positivity
  refine ⟨?_,he⟩
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left (show weight M z ^ 2 < 1 by nlinarith) hp]

theorem far_error (hm : (16:ℝ) ≤ M) (hx : |x| ≤ M/2) (hz : M/16 < |z|)
    (h : x-z ≠ 0) (h' : x+M-z ≠ 0) (h'' : x-M-z ≠ 0) :
    |remainder M x z| ≤ 8*log M * weight M z + 2 * peaks M x z := by
  have hp : (0:ℝ)<M := by linarith
  obtain ⟨hw,he⟩ := outside_weight hm hz
  have hw' : 0 < weight M z := by linarith
  have hu := log_le_log (abs_pos.mpr h) (show |x-z| ≤ (M:ℝ)*weight M z^2 by
    rw [he];linarith [abs_sub x z])
  rw [log_mul hp.ne' (by positivity),log_pow,Nat.cast_ofNat] at hu
  have hsp : 0 ≤ peaks M x z ∧ -log |x-z| ≤ peaks M x z := by
    unfold peaks
    rw [spike_value one_pos h,log_one]
    constructor <;> linarith [le_max_right 0 (0-log |x-z|),le_max_left 0 (0-log |x-z|),
      spike_nn one_pos h',spike_nn one_pos h'']
  have h1 := (clip_base (Nat.cast_pos.mp hp) hx).2
  have h2 := all_peaks hm hx h h' h''
  have hl := large_log hm
  rw [remainder,offset,abs_le]
  constructor <;> linarith [hsp.1,hsp.2,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
    (abs_le.mp h2).2,(abs_le.mp (scale_bound hm)).1,(abs_le.mp (scale_bound hm)).2,
    log_le_sub_one_of_pos hw',mul_le_mul_of_nonneg_right hl hw'.le,
    mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ log M)]
end Mimics.Endpoint.Seam
