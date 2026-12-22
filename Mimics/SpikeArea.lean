module

public import Mimics.SmoothChord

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

def spike (d : ℝ) := (Set.Ioc (-d) d).indicator (fun u => log d-log u)

theorem spike_area (hd : 0 < d) :
    Integrable (spike d) ∧ (∫ u, spike d u) = 2*d := by
  have hh : IntervalIntegrable (fun u => log d-log u) volume (-d) d :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
  have hl : -d ≤ d := by linarith
  constructor
  · exact hh.1.integrable_indicator measurableSet_Ioc
  rw [spike,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,smul_eq_mul,integral_log,log_neg_eq_log]
  ring

theorem spike_value (hd : 0 < d) (hy : y ≠ 0) :
    spike d y = max 0 (log d-log |y|) := by
  by_cases hh : y ∈ Set.Ioc (-d) d
  · rw [spike,Set.indicator_of_mem hh,max_eq_right
      (sub_nonneg.mpr (log_le_log (abs_pos.mpr hy) (abs_le.mpr ⟨hh.1.le,hh.2⟩))),log_abs]
  have hs : d ≤ |y| := le_of_not_gt fun h =>
    hh ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  rw [spike,Set.indicator_of_notMem hh,max_eq_left (sub_nonpos.mpr (log_le_log hd hs))]

theorem spike_nn (hd : 0 < d) (hy : y ≠ 0) : 0 ≤ spike d y := by
  rw [spike_value hd hy];exact le_max_left _ _

theorem spike_zero (hd : 0 < d) (hy : d ≤ |y|) : spike d y = 0 := by
  rw [spike_value hd (abs_pos.mp (hd.trans_le hy)),
    max_eq_left (sub_nonpos.mpr (log_le_log hd hy))]

def tailOne (d : ℝ) := (Set.Ioi (d^4)).indicator (fun z : ℝ => z ^ (-(3/2):ℝ))
def tails (d z : ℝ) := tailOne d z + tailOne d (-z)

theorem tailOne_area (hd : 0 < d) :
    Integrable (tailOne d) ∧ (∫ z, tailOne d z) = 2/d^2 := by
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1)
    (by positivity : 0 < d^4)).integrable_indicator measurableSet_Ioi,?_⟩
  rw [tailOne,integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num)
    (by positivity),←Real.rpow_natCast_mul hd.le,show (↑(4:ℕ):ℝ) * (-(3/2)+1)= -(↑(2:ℕ):ℝ)
    by norm_num,Real.rpow_neg hd.le,Real.rpow_natCast]
  ring

theorem tails_area (hd : 0 < d) :
    Integrable (tails d) ∧ (∫ z, tails d z) = 4/d^2 := by
  obtain ⟨hi,he⟩ := tailOne_area hd
  refine ⟨hi.add hi.comp_neg,?_⟩
  rw [show tails d = fun z => tailOne d z + tailOne d (-z) from rfl,integral_add hi hi.comp_neg,
    integral_neg_eq_self,he]
  ring

theorem tails_val (d z : ℝ) :
    tails d z = if d^4 < |z| then |z|^(-(3/2):ℝ) else 0 := by
  have h : 0 ≤ d^4 := by positivity
  rcases le_total 0 z with h1|h1
  · simp [tails,tailOne,Set.indicator,abs_of_nonneg h1,show ¬d^4 < -z by linarith]
  simp [tails,tailOne,Set.indicator,abs_of_nonpos h1,show ¬d^4 < z by linarith]

end Mimics.Endpoint
