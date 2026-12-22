module

public import Mimics.IntervalFluct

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

def baseRadius (N : ℕ) (d : ℝ) := ⌈4*max d √(N:ℝ)⌉₊
def ringIndex (N : ℕ) (d : ℝ) (i : ℕ) := baseRadius N d * 2^i
def InRing (N : ℕ) (d : ℝ) (r : ℕ) :=
  4*d ≤ r ∧ 4*√(N:ℝ) ≤ r ∧ 8*r ≤ N

theorem ring_start (_hd : 1 ≤ d) (N i : ℕ) :
    4*d ≤ (ringIndex N d i:ℝ) ∧ 4*√(N:ℝ) ≤ (ringIndex N d i:ℝ) := by
  have h1 := Nat.le_ceil (4*max d √(N:ℝ))
  have h2 : (baseRadius N d:ℝ) ≤ ringIndex N d i := by
    unfold ringIndex
    rw [Nat.cast_mul]
    apply le_mul_of_one_le_right (by positivity)
    exact_mod_cast (by positivity : 0 < (2:ℕ)^i)
  unfold baseRadius at h2
  constructor <;> linarith [le_max_left d √(N:ℝ),le_max_right d √(N:ℝ)]

theorem double_index (N : ℕ) (d : ℝ) (i : ℕ) :
    ringIndex N d (i+1) = 2*ringIndex N d i := by unfold ringIndex;rw [pow_succ];ring

theorem limit_index (hd : 1 ≤ d) (N : ℕ) :
    ∃ m : ℕ, (∀ i < m, InRing N d (ringIndex N d i)) ∧ N < 8*ringIndex N d m := by
  have hp : 1 ≤ baseRadius N d := by
    have hh := (ring_start hd N 0).1
    simp only [ringIndex,pow_zero,mul_one] at hh
    exact_mod_cast (show (1:ℝ) ≤ baseRadius N d by linarith)
  have he : ∃ i, N < 8*ringIndex N d i := by
    refine ⟨N, (Nat.lt_two_pow_self).trans_le ?_⟩
    unfold ringIndex
    exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨Nat.find he,fun i hi => ⟨(ring_start hd N i).1,(ring_start hd N i).2,
    not_lt.mp (Nat.find_min he hi)⟩,Nat.find_spec he⟩

theorem log_rings (hd : 1 ≤ d) (hn : 1 ≤ N) (hm : N < 8*ringIndex N d m) :
    Cuts.ell N d ≤ 13+2*(m:ℝ) := by
  have hd0 := zero_lt_one.trans_le hd
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ max d √(N:ℝ) := hd.trans (le_max_left _ _)
  have hpos := zero_lt_one.trans_le ht
  have hx : (baseRadius N d:ℝ) ≤ 8*max d √(N:ℝ) := by
    unfold baseRadius
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*max d √(N:ℝ) by positivity)]
  have h1 : (N:ℝ) ≤ 2^(m+6)*max d √(N:ℝ) := by
    have hh : (N:ℝ) < 8*(baseRadius N d * (2:ℝ)^m) := by
      unfold ringIndex at hm;exact_mod_cast hm
    rw [pow_add]
    linarith only [hh,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (2:ℝ)^m)]
  have h2 := Real.log_le_log hn0 h1
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at h2
  have h3 := mul_le_mul_of_nonneg_left Cuts.log_two (show 0 ≤ (m:ℝ)+6 by positivity)
  unfold Cuts.ell
  rw [log_div hn0.ne' hd0.ne',add_comm 1,←le_sub_iff_add_le]
  apply max_le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  rcases le_total d √(N:ℝ) with h|h
  · rw [max_eq_right h,log_sqrt hn0.le] at h2
    linarith [log_nonneg hd]
  · rw [max_eq_left h] at h2
    linarith [Nat.cast_nonneg (α:=ℝ) m]

end Mimics.Endpoint
