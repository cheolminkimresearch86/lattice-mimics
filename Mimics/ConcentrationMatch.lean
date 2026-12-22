module

public import Mimics.ConcentrationSpec
public import Mimics.LocalTail
public import Mimics.IndependentTail

@[expose] public section
open MeasureTheory
namespace Mimics

theorem projection_bound : ProjectionBoundGoal := by
  intro ι κ _ _ _ _ V hv p h0 he f c hf hc u hu
  have hp : p = FiniteLaw.weight V := by
    funext t
    by_cases h : t.card = Fintype.card κ
    · let e : t ≃ κ := Fintype.equivOfCardEq (by simpa using h)
      exact (he t e).trans (FiniteLaw.weight_order V hv t e).symm
    · simp [FiniteLaw.weight,h,h0 t h]
  subst p
  exact Cover.projection_tail V hv hf hc hu

theorem local_bound : LocalBoundGoal := by
  intro a ha P hp ι _ _ s hs f c hf hc u hu
  have he (N : Counts) :
      Finset.univ.filter (fun j => N (s j) = 1) = Cover.observe s N := by
    ext
    simp [Cover.observe,Cover.readBits,Binary.decode]
  dsimp only
  simp_rw [he]
  exact Cover.local_tail ha hp hs hf hc hu

theorem independent_bound : IndependentBoundGoal :=
  by
    intro Ω ι _ _ μ _ X a b hi hm hx hv u hu
    exact Bounds.independent_tail hi hm hx hv hu

end Mimics
