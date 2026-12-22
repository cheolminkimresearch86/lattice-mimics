module

public import Mimics.LiftMoment

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}


variable {P : Measure Counts}

def Approaches (a B c : ℝ) (μ : ProbabilityMeasure Path3) : Prop :=
  ∃ (l : ℕ → ℕ) (W : ∀ i, (Fin (l i) → Fin (size a (l i))) → ℝ)
    (h : ∀ i, StrongCircle (size a (l i)) (l i) (band B (l i)) c (W i)),
    Tendsto l atTop atTop ∧ Tendsto (fun i => approx (h i)) atTop (𝓝 μ)

theorem limit_exists (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ c : ℝ, 0 < c ∧ ∃ μ, Approaches a B c μ := by
  obtain ⟨c,hc,hf⟩ := hits ha ha' hb hp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  let l := fun i : ℕ => i+N+1
  have hl (i : ℕ) : ∃ w, StrongCircle (size a (l i)) (l i) (band B (l i)) c w :=
    hN _ (show N ≤ i+N by omega)
  choose W hw using hl
  obtain ⟨μ,_,φ,hφ,hh⟩ := isCompact_univ.tendsto_subseq (x:=fun i => approx (hw i))
    (fun _ => Set.mem_univ _)
  have ht : Tendsto l atTop atTop := tendsto_atTop_mono
    (fun i => show i ≤ l i by unfold l; omega) tendsto_id
  exact ⟨c,hc,μ,l ∘ φ,fun i => W (φ i),fun i => hw (φ i),ht.comp hφ.tendsto_atTop,hh⟩

theorem limit_moments (ha : 0 < a) {μ : ProbabilityMeasure Path3} (h : Approaches a B c μ) :
    (∀ k, μ.map (roll k) = μ) ∧ moment0 Nat.cast μ = a ∧ c*a ≤ moment0 fall2 μ := by
  obtain ⟨l,W,hw,ht,hu⟩ := h
  have hr := (ratio ha).comp ht
  refine ⟨fun k => ?_,?_,?_⟩
  · have he := ((ProbabilityMeasure.continuous_map (roll_cont k)).tendsto μ).comp hu
    simp only [Function.comp_def,mix_invariant] at he
    exact tendsto_nhds_unique he hu
  · have he := ((moment0_cont Nat.cast).tendsto μ).comp hu
    simp only [Function.comp_def,approx_mean] at he
    exact tendsto_nhds_unique he hr
  · exact le_of_tendsto_of_tendsto (hr.const_mul c) (((moment0_cont fall2).tendsto μ).comp hu)
      (Eventually.of_forall (fun i => approx_contact (hw i)))

def asCounts (μ : ProbabilityMeasure Path3) : Measure Counts :=
  (μ : Measure Path3).map readPath

theorem counts_prob (μ : ProbabilityMeasure Path3) : IsProbabilityMeasure (asCounts μ) :=
  ⟨by rw [asCounts,Measure.map_apply read_cont.measurable MeasurableSet.univ,Set.preimage_univ,
    measure_univ]⟩

theorem counts_bound (μ : ProbabilityMeasure Path3) : ∀ᵐ N ∂asCounts μ, ∀ j, N j ≤ 2 := by
  apply (ae_map_iff read_cont.measurable.aemeasurable (by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const)).mpr
  exact Eventually.of_forall fun X j => Nat.le_of_lt_succ (X j).isLt

theorem counts_moment (μ : ProbabilityMeasure Path3) (g : ℕ → ℝ) :
    ∫ N, g (N 0) ∂asCounts μ = moment0 g μ := by
  have hm : Measurable (fun N : Counts => g (N 0)) :=
    (measurable_of_countable g).comp (measurable_pi_apply _)
  rw [asCounts,integral_map read_cont.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem counts_invariant {μ : ProbabilityMeasure Path3} (h : ∀ k, μ.map (roll k) = μ)
    (k : ℤ) : (asCounts μ).map (shift k) = asCounts μ := by
  have hm : Measurable (shift k) := Measurable.of_eval fun j => measurable_pi_apply (j+k)
  have he : shift k ∘ readPath = readPath ∘ roll k := rfl
  rw [asCounts,Measure.map_map hm read_cont.measurable,he,←Measure.map_map
    read_cont.measurable (roll_cont k).measurable,← ProbabilityMeasure.toMeasure_map,h]

theorem positive_limit (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ c : ℝ, 0 < c ∧ ∃ μ, Approaches a B c μ ∧
      IsProbabilityMeasure (asCounts μ) ∧
      (∀ k, (asCounts μ).map (shift k) = asCounts μ) ∧
      (∀ᵐ N ∂asCounts μ, ∀ j, N j ≤ 2) ∧
      (∫ N, (N 0:ℝ) ∂asCounts μ) = a ∧
      c*a ≤ contact (asCounts μ) ∧ 0 < contact (asCounts μ) := by
  obtain ⟨c,hc,μ,hμ⟩ := limit_exists ha ha' hb hp h
  obtain ⟨hi,h1,h2⟩ := limit_moments ha hμ
  have he : contact (asCounts μ) = moment0 fall2 μ := counts_moment μ fall2
  exact ⟨c,hc,μ,hμ,counts_prob μ,counts_invariant hi,counts_bound μ,
    (counts_moment μ Nat.cast).trans h1,h2.trans_eq he.symm,
    lt_of_lt_of_le (mul_pos hc ha) (h2.trans_eq he.symm)⟩

end Mimics.Quad
