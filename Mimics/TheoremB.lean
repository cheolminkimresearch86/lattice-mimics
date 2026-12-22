module

public import Mimics.PhaseRate

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model
namespace Mimics

/-- Paper I, Theorem B. A single count law serves all offsets and orders. -/
theorem theorem_B : TheoremB := by
  intro a B ha hu hb P hp hs
  obtain ⟨hw,hp',_⟩ := Quad.reserve ha hu hb hp hs
  obtain ⟨Q,hq,he,hc,hm,hd,hf⟩ := Quad.ergodic_positive ha hu hb hp hs
  exact ⟨hw,fun θ _ => hp' θ,Q,hq,he,hc,hd,fun θ _ => hf θ,
    fun _ hη => Quad.independent_mimic hb hc hf hη,Quad.flow_ergodic ha he,
    Quad.intensity ha he.1 hc hm,Quad.ordered ha he.1 hc⟩

end Mimics
