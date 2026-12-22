module

public import Mimics.PrefixSuccess

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}

def length (t : ℕ) := t^16
def guard (t : ℕ) := t^8
def radius (t : ℕ) := length t + guard t
def innerN (t : ℕ) := length t - 2*guard t
def cutN (t : ℕ) := innerN t + guard t
def tol (t : ℕ) := 16*(t:ℝ)^9
def targets (P : Measure Counts) (t : ℕ) := typical P (length t) (radius t) (tol t)

variable {t : ℕ}

theorem scale_id (ht : 2 ≤ t) :
    innerN t + guard t + guard t = length t := by
  have h : 2 ≤ t^8 := ht.trans (le_self_pow₀ (by omega) (by decide))
  have hh : t^16 = t^8*t^8 := by rw [←pow_add]
  have hu : 2*t^8 ≤ t^16 := (Nat.mul_le_mul_right (t^8) h).trans_eq hh.symm
  unfold innerN length guard;omega

theorem guard_fit (t : ℕ) : guard t ≤ length t := by
  by_cases ht : t = 0
  · simp [ht,guard,length]
  exact Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 16)

theorem radius_bound (t : ℕ) : 2*radius t ≤ 4*length t := by
  have := guard_fit t
  unfold radius;omega

theorem radius_cast (t : ℕ) : ((2*radius t:ℕ):ℝ) ≤ 4*(t:ℝ)^16 := by
  exact_mod_cast radius_bound t

theorem stage_mesh (ht : 2 ≤ t) :
    (∀ i ∈ win (length t), |(i:ℝ)| ≤ 2*(length t:ℝ)) ∧
      (win (length t)).card ≤ 5*(length t:ℝ) := by
  have h : 0 < length t := pow_pos (by omega : 0 < t) _
  constructor
  · intro i hi
    have hh := mem_win.mp hi
    exact_mod_cast (show |i| ≤ 2*(length t:ℤ) by rw [abs_le];omega)
  · rw [card_win];exact_mod_cast (by omega : 2*length t+1 ≤ 5*length t)

theorem tol_large (ht : 2 ≤ t) :
    (t:ℝ)^9 + 2 + 4*((radius t:ℝ) - innerN t) ≤ tol t := by
  have hx : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have he : radius t = innerN t + guard t + guard t + guard t := by rw [scale_id ht];rfl
  rw [he,tol,guard]
  push_cast
  linarith [pow_le_pow_right₀ hx (show 8 ≤ 9 by decide),one_le_pow₀ hx (n:=9)]

theorem cut_top : Tendsto cutN atTop atTop := by
  refine tendsto_atTop_mono (f:=guard) (fun t => Nat.le_add_left _ _) ?_
  exact tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)

theorem length_top : Tendsto (fun t => (length t:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : (16:ℕ) ≠ 0))

end Mimics.Pattern
