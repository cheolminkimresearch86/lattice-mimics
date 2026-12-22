module

public import Mimics.NearShell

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

def sumTail (j : ℕ) := (2*(j:ℝ)^2 + 8*j + 12) / 2^j

theorem sumTail_diff (j : ℕ) :
    sumTail j - sumTail (j+1) = ((j:ℝ)+1)^2/2^j := by
  rw [sumTail,sumTail,Nat.cast_succ,pow_succ];ring

theorem shell_sum (ha : 0 ≤ A) (hi : IntervalIntegrable f volume p q)
    (r : ℕ → ℝ) (hr : r 0 = p) (hv : ∀ j, r j ∈ Set.uIcc p q)
    (ht : Tendsto r atTop (𝓝 q))
    (he : ∀ j, |∫ t in r j..r (j+1), f t| ≤ A * (((j:ℝ)+1)^2/2^j)) :
    |∫ u in p..q, f u| ≤ 12*A := by
  have hh : ∀ j, |∫ u in p..r j, f u| ≤ A*(12-sumTail j) := by
    intro j
    induction j with
    | zero => simp [hr,sumTail]
    | succ j ih =>
      have h1 := hi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (hv j))
      have h2 := hi.mono_set (Set.uIcc_subset_uIcc (hv j) (hv (j+1)))
      rw [←intervalIntegral.integral_add_adjacent_intervals h1 h2]
      apply (abs_add_le _ _).trans
      apply (add_le_add ih (he j)).trans_eq
      rw [←sumTail_diff];ring
  have hu := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
  have hf := (hu q Set.right_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hv⟩)
  refine le_of_tendsto hf.abs (Eventually.of_forall fun j => (hh j).trans ?_)
  have hn : 0 ≤ sumTail j := by unfold sumTail;positivity
  nlinarith

theorem width_limit (d : ℝ) : Tendsto (width d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4))

end Mimics.Endpoint
