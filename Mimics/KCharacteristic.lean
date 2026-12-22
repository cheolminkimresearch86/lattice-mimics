module

public import Mimics.KObservable
public import Mimics.KAnalytic

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

variable {s t : ℝ} {X : Measure Config}

theorem obs_bound (q : Probe s t) :
    ∃ M : ℝ, 0 < M ∧ ∀ C, |obs q C| ≤ M * C.realCount (Set.Icc s t) := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=s) (b:=t)).exists_bound_of_continuousOn
    q.smooth.continuous.continuousOn
  refine ⟨|D|+1,by positivity,fun C => ?_⟩
  rw [obs,realCount_localN]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => |D| + 1) ?_).trans ?_)
  · intro l _
    rw [←Real.norm_eq_abs]
    exact (hD _ ((labelsIn_mem _ _ _ _).mp l.property)).trans ((le_abs_self D).trans (by linarith))
  · simp [localN,mul_comm,add_mul]

theorem obs_char (h : KLaw X) (w : ℝ) (q : Probe s t) :
    (∫ C, Complex.exp (Complex.I * (obs q C:ℂ)) ∂X.map (move w)) =
      ∫ C, Complex.exp (Complex.I * (obs q C:ℂ)) ∂X := by
  obtain ⟨M,hm,hb⟩ := obs_bound q
  have h' := moved_K h w
  exact exponential_unique (integrable_strip h' hm (obs_int h' q) hb)
    (integrable_strip h hm (obs_int h q) hb) (obs_moments h w q)

end Mimics.HalfTest
