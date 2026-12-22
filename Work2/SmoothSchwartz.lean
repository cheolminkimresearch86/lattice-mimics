module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Work2
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
/-- Compactly supported smooth functions are Schwartz. -/
def schwartzOfCompactSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : U → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SchwartzMap U F where
  toFun := f
  smooth' := hf
  decay' := by
    intro k n
    have hs : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (hc.iteratedFDeriv n).norm.mul_left
    have hh : Continuous (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hh
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

end Work2
