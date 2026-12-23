module
public import Revision.SchwartzPulse
public import Revision.DWitness
public import Revision.Route
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set
open scoped FourierTransform
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 1100000
variable {a B : ℝ}


theorem physical_test (ha : 0 < a) (hw : a*(1+B) ≤ 1) :
    ∃ f : SchwartzMap ℝ ℂ,
      (∀ x, f x = (physicalPulse a x:ℂ)) ∧
      (∀ j : ℤ, physicalPulse a (a*j) = if j = 0 then 1 else 0) ∧
      Disjoint (tsupport (𝓕 (f : ℝ → ℂ))) (Icc (-(3*(1+B))) (3*(1+B))) := by
  obtain ⟨F,hF⟩ := phi_schwartz
  refine ⟨Paper.stretch F ha,?_,?_,?_⟩
  · intro x
    rw [physicalPulse,div_eq_inv_mul]
    exact congrFun hF (a⁻¹*x)
  · intro j
    rw [physicalPulse,mul_div_cancel_left₀ _ ha.ne',phi_grid]
  refine Set.disjoint_left.mpr fun ξ hξ hmem => ?_
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hξ
  have h : |a*ξ| < 12 := by
    rw [abs_mul,abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr hmem) ha.le]
  have ht : Continuous (fun η : ℝ => |a*η|) := by fun_prop
  filter_upwards [(ht.tendsto ξ).eventually (gt_mem_nhds h)] with η hη
  rw [Paper.stretch_fourier,hF,phi_transform _ (.inl (le_of_lt hη)),smul_zero]
  rfl

/-- Proposition 9.2 for a given reference law, via the derivative construction. -/
theorem proposition_9_2 (a B : ℝ) (ha : 0 < a) (hb : 0 < B) (hw : a*(1+B) ≤ 1)
    (P : Measure Counts) (hp : Sampled a P) :
    calibrated ha B (uniform.prod P) ∧
    ∃ J, calibrated ha B J ∧ physical ha J ≠ physical ha (uniform.prod P) ∧
      (physical ha J).map (move a) ≠ physical ha J ∧
      (∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q) ∧
      J.map Prod.snd ≠ P := by
  obtain ⟨Q,c,hq,_,_,h0,hj,h1,h2,h3,h4,_⟩ := derivative_witness ha hb hw
  have he := (reference a ⟨ha,by nlinarith⟩).unique hq hp
  subst Q
  exact ⟨h0,tilt c P,hj,h1,h2,h3,h4⟩

end Mimics.Coupling.Derivative
