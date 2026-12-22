module

public import Mimics.CutPattern

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cover Mimics.Cycle MeasureTheory Filter Topology
open scoped Classical
variable {N : ℕ} {a H ρ c C : ℝ} {P : Measure Counts}
theorem obs_meas {D : ℕ} (s : Fin D → ℤ) (F : Finset (Fin D) → Prop) :
    MeasurableSet {X | F (observe s X)} := by
  have he : {X | F (observe s X)} = ⋃ T ∈ univ.filter F, {X | observe s X = T} := by
    ext X;simp
  rw [he]
  exact Finset.measurableSet_biUnion _ (fun T _ => observe_meas s T)
theorem localPr [IsProbabilityMeasure P] {D : ℕ} (s : Fin D → ℤ) (F : Finset (Fin D) → Prop) :
    P.real {X | F (observe s X)} = ∑ T, localLaw P s T * ind (F T) := by
  rw [← integral_local s (fun T => ind (F T))]
  have he : (fun X => ind (F (observe s X))) =
      Set.indicator {X | F (observe s X)} (fun _ => (1:ℝ)) := by
    funext X;by_cases hh : F (observe s X) <;> simp [ind,Set.indicator,hh]
  rw [he,integral_indicator_const _ (obs_meas s F)]
  simp
theorem chosen_preimage :
    {X | Chosen N H ρ c C X} =
    shift (-((2*N:ℕ):ℤ)) ⁻¹' {X | Admits N H ρ c C (observe (Gaps.sites (4*N+1)) X)} := by
  ext X;exact (centered_pattern X).symm
theorem chosen_meas : MeasurableSet {X | Chosen N H ρ c C X} := by
  rw [chosen_preimage]
  exact (translateIndices _).measurable (obs_meas _ (Admits N H ρ c C))

theorem observed_cut (hp : Sampled a P) :
    P.real {X | Chosen N H ρ c C X} =
      ∑ T, localLaw P (Gaps.sites (4*N+1)) T * ind (Admits N H ρ c C T) := by
  have := hp.1
  have hm : Measurable (shift (-((2*N:ℕ):ℤ))) := (translateIndices _).measurable
  rw [chosen_preimage,← map_measureReal_apply hm
    (obs_meas _ (Admits N H ρ c C)),Binary.reference_stationary hp]
  exact localPr _ _
theorem cut_limit (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    Tendsto (fun m => Pr (prob (period m) (modes a m)) (Admits N H ρ c C)) atTop
      (𝓝 (P.real {X | Chosen N H ρ c C X})) := by
  rw [observed_cut hp]
  refine (average_limit ha hp (Gaps.sites (4*N+1)) (fun T => ind (Admits N H ρ c C T))).congr' ?_
  apply Eventually.of_forall
  intro m
  apply sum_congr rfl
  intro T _
  have he : residue (period_pos m) ∘ Gaps.sites (4*N+1) =
      Quad.seg (period_pos m) 0 (4*N+1) := by funext i;simp [Quad.seg,Gaps.sites]
  rw [he]
  change _ * ind (Admits N H ρ c C (Quad.slab (period_pos m) 0 (4*N+1) T)) =
    _ * ind (Admits N H ρ c C T)
  rw [← full_pattern]
theorem chosen_many (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real {X | Chosen N H (rho P) c 10000 X} := by
  obtain ⟨c,hc,h⟩ := eventual_cycle ha hp
  refine ⟨c,hc,?_⟩
  intro H hH
  filter_upwards [h H hH] with N hN
  exact ge_of_tendsto (cut_limit ha hp) hN

end Mimics.Cuts
