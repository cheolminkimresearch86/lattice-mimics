module

public import Mimics.OffsetSquare

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
def clip (n : ℕ) (x : ℝ) := max (-(n:ℝ)) (min n x)

theorem clip_cont (n : ℕ) : Continuous (clip n) := by unfold clip; fun_prop
theorem clip_norm (n : ℕ) (x : ℝ) : ‖clip n x‖ ≤ (n:ℝ) := by
  rw [Real.norm_eq_abs,abs_le,clip]
  exact ⟨le_max_left _ _,max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

theorem clip_diff (n : ℕ) (x y : ℝ) : ‖clip n (x+y) - clip n x‖ ≤ ‖y‖ := by
  simp only [Real.norm_eq_abs,clip]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp

theorem clip_eventual (x : ℝ) : ∀ᶠ n in atTop, clip n x = x := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |x|)] with n hn
  obtain ⟨h1,h2⟩ := abs_le.mp hn
  rw [clip,min_eq_right h2,max_eq_right h1]

end Mimics.Alignment
