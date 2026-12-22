module

public import Mimics.SubsampleSpec
public import Mimics.ThinBound
public import Mimics.ConcentrationMatch

@[expose] public section
namespace Mimics

theorem uniform_bound : UniformTailGoal := by
  intro ι κ _ _ _ _ V hv p h0 he t ht q hq
  have hp : p = FiniteLaw.weight V := by
    funext T
    by_cases h : T.card = Fintype.card κ
    · let e : T ≃ κ := Fintype.equivOfCardEq (by simpa using h)
      exact (he T e).trans (FiniteLaw.weight_order V hv T e).symm
    · simp [FiniteLaw.weight,h,h0 T h]
  subst p
  have heq : q = Thin.subsample (FiniteLaw.weight V) t := by
    funext T
    simp only [hq,Thin.subsample,Thin.keep,Finset.mem_powersetCard]
  subst q
  have hw := Thin.fixed_projection hv
  have hm := Thin.fixed_subsample hw ht
  refine ⟨hm.nn,hm.norm,fun _ _ hf => ⟨Stable.fixed_zero hm hf,?_⟩⟩
  intro hc u hu
  exact Stable.subsample_tail hw ht (Stable.upper_projection hv) hf hc hu

theorem constant_match : ConstantGoal :=
  ⟨fun _ _ hf h => Cover.zero_variance hf h,fun _ _ _ _ hx hv => Bounds.independent_zero hx hv⟩

theorem lemma_2_2 : UniformTailGoal ∧ ProjectionBoundGoal ∧ LocalBoundGoal ∧
    IndependentBoundGoal ∧ ConstantGoal :=
  ⟨uniform_bound,projection_bound,local_bound,independent_bound,constant_match⟩

end Mimics
