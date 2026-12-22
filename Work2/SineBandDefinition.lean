module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Notation.Indicator

@[expose] public section

/-! The original rectangular frequency window and its complex sine-band specialization. -/
noncomputable section
open Set
namespace Work2.Cutoffs
noncomputable def box (r : ℝ) : ℝ → ℝ := (Icc (-r) r).indicator 1
end Work2.Cutoffs
namespace Work2.Arithmetic
def sineBandIndicator (s : ℝ) : ℂ := (Cutoffs.box (1/2) s:ℂ)
end Work2.Arithmetic
