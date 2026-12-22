module

public import Mimics.IndependentOffset
public import Mimics.GridEmbedding

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {ha : 0 < a}
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure Counts} [IsProbabilityMeasure Q]

theorem stat_at_zero (C : Config) (F : SchwartzMap (Coordinates r) ℂ) :
    stat F 0 C = C.factorialSum F := by
  have he : translated F (fun _ => 0) = F := by
    ext x
    rw [translated_apply]
    change F (x + 0) = _
    rw [add_zero]
  rw [stat,he]

theorem independent_order (d : Frame B r (ν.prod Q) (seen ha)) (hν : OnUnit ν) :
    AtOrder B (fixed ha 0 Q) r := by
  intro F hf
  have hs : ∀ᵐ N ∂Q, Ready (grid ha 0 N) := by
    have hh := Measure.ae_ae_of_ae_prod (base_ready d)
    obtain ⟨_,h⟩ := hh.exists
    exact h
  have hi : Integrable (fun N => stat F 0 (grid ha 0 N)) Q :=
    (Integrable.comp_snd_iff (μ := ν) (ν := Q) (f := fun N => stat F 0 (grid ha 0 N))
      (by exact IsProbabilityMeasure.ne_zero _)).mp (base_int d (unit_prod hν Q) F 0)
  have he := independent_zero d hν hf 0
  rw [defect_prod,sub_eq_zero] at he
  simp_rw [stat_at_zero] at hi he
  unfold fixed
  rw [(embedding_grid ha 0).integral_map]
  exact ⟨(embedding_grid ha 0).ae_map_iff.mpr (hs.mono fun _ hx => hx r F),
    (embedding_grid ha 0).integrable_map_iff.mpr hi,he⟩

theorem snd_probability (J : Measure Joint) [IsProbabilityMeasure J] :
    IsProbabilityMeasure (J.map Prod.snd) :=
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

theorem stationary_order {J : Measure Joint} [IsProbabilityMeasure J]
    (d : Frame B r J (seen ha)) (d₁ : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) : AtOrder B (fixed ha 0 (J.map Prod.snd)) r := by
  have := snd_probability J
  let _ := uniform_phase.1
  refine independent_order (ν := uniform) ?_ uniform_phase.2
  rwa [← stationary_phase d₁ hj hs]

end Mimics.Alignment
