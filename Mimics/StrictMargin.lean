module

public import Mimics.SeparatorWidth

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}
open Real Mimics.Cycle
open Quad (block block_turn block_add forward sn)
variable {E : ℝ} {T : Finset (Fin M)} {z : ℕ → ℕ}
variable {t : ℕ} {x y : ℝ} {i j : ℤ}

theorem over_small (ht : 1 ≤ t) : over t ≤ 3/(t:ℝ) := by
  have hp : 0 < t := ht
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [over,timesD,order,length]
  push_cast
  field_simp
  linarith [one_le_pow₀ h (n:=15),le_self_pow₀ h (by decide : 16 ≠ 0)]

theorem toll_small (ht : 1 ≤ t) :
    tol t/(2*((2*radius t:ℕ):ℝ)) ≤ 4/(t:ℝ) := by
  have hr : 0 < radius t := (Nat.zero_le _).trans_lt (guard_pos ht)
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hl : (t:ℝ)^16 ≤ radius t := by exact_mod_cast (guard_pos ht).le
  rw [tol,div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  linarith [pow_le_pow_right₀ h (by decide : 10 ≤ 16)]

theorem band_budget (ht : 1 ≤ t) (hs : S ∈ targets P t) :
    bandCost t S ≤ threshold P + 7/(t:ℝ) := by
  have hr : 0 < radius t := (Nat.zero_le _).trans_lt (guard_pos ht)
  have hp : 0 < ((2*radius t:ℕ):ℝ) := by positivity
  have hu := degree_bound (typical_iff.mp hs).2
  rw [bandCost]
  apply le_trans (add_le_add (over_small ht) (div_le_div_of_nonneg_right hu (by positivity)))
  rw [add_div]
  have he : ((2*radius t:ℕ):ℝ)*(1-rho P)/(2*((2*radius t:ℕ):ℝ)) = threshold P := by
    rw [threshold];field_simp
  rw [he]
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl (toll_small ht)))
  exact le_of_eq (by ring)

theorem eventual_budget (h : threshold P < a*B) :
    ∀ᶠ t in atTop, 110000 ≤ t ∧ ∀ S ∈ targets P t, bandCost t S < a*B := by
  have hh := tendsto_natCast_atTop_atTop.const_div_atTop (7:ℝ)
  filter_upwards [eventually_ge_atTop 110000,hh.eventually (gt_mem_nhds (sub_pos.mpr h))]
    with t ht hr
  exact ⟨ht, fun _ hs => lt_of_le_of_lt (band_budget (by omega) hs) (by linarith)⟩

end Mimics.Pattern
