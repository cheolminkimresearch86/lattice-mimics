module

public import Mimics.PathSeries

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

variable {μ : ProbabilityMeasure Path3} {P : Measure Counts} {b : ℝ}

def Identities (ha : 0 < a) (b : ℝ) (μ : ProbabilityMeasure Path3) : Prop :=
  ∀ (θ : ℝ) (r : ℕ), 1 ≤ r → ∀ F : SchwartzMap (Coordinates r) ℂ, Box b F →
    (∫ X, pathTest ha θ F X ∂(μ : Measure Path3)) = ∫ x, F x * (sineDensity x:ℂ)

def StablePath (ha : 0 < a) (b : ℝ) (μ : ProbabilityMeasure Path3) : Prop :=
  (∀ k, μ.map (roll k) = μ) ∧ moment0 Nat.cast μ = a ∧ Identities ha b μ

theorem path_mimic (ha : 0 < a) (h : Identities ha b μ) (θ : ℝ) :
    Mimic b (fixed ha θ (asCounts μ)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (embedding_grid ha θ).measurable.aemeasurable).mpr
    (counts_prob μ),fun k hk F hf => ?_⟩
  refine ⟨(embedding_grid ha θ).ae_map_iff.mpr ?_,
    (embedding_grid ha θ).integrable_map_iff.mpr ?_,?_⟩
  · exact (counts_bound μ).mono fun N hn => bounded_series ha θ F hn
  · exact read_emb.integrable_map_iff.mpr ((path_cont ha θ F).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  · rw [fixed,(embedding_grid ha θ).integral_map,asCounts,read_emb.integral_map]
    exact h θ k hk F hf

theorem approach_stable (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a*B < threshold P) (hb : b < B) (ht : Approaches a B c μ) :
    StablePath ha b μ := by
  obtain ⟨hi,hm,_⟩ := limit_moments ha ht
  refine ⟨hi,hm,fun θ k hk F hf => ?_⟩
  rw [path_integral,transfer_all ha ha' hB hb hp ht θ hf,reference_series ha hp]
  have hw := (reserve ha ha' hB hp h).1
  exact (sampled_order hp ha (by nlinarith : a*(1+b) ≤ 1) θ k F hf).2.2

theorem stable_positive (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a*B < threshold P) :
    ∃ μ, StablePath ha B μ ∧ 0 < moment0 fall2 μ := by
  obtain ⟨b,hb,hu⟩ := exists_between ((lt_div_iff₀' ha).mpr h)
  have hh := (lt_div_iff₀' ha).mp hu
  obtain ⟨c,hc,μ,ht⟩ := limit_exists ha ha' (hB.trans hb) hp hh
  exact ⟨μ,approach_stable ha ha' (hB.trans hb) hp hh hb ht,
    (mul_pos hc ha).trans_le (limit_moments ha ht).2.2⟩

theorem stationary_positive (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a*B < threshold P) :
    ∃ Q : Measure Counts, IsProbabilityMeasure Q ∧ (∀ k, Q.map (shift k) = Q) ∧
      (∀ᵐ N ∂Q, ∀ j, N j ≤ 2) ∧ (∫ N, (N 0:ℝ) ∂Q) = a ∧ 0 < contact Q ∧
      ∀ θ : ℝ, Mimic B (fixed ha θ Q) := by
  obtain ⟨μ,hm,hh⟩ := stable_positive ha ha' hB hp h
  exact ⟨asCounts μ,counts_prob _,counts_invariant hm.1,counts_bound _,
    (counts_moment μ Nat.cast).trans hm.2.1,
    hh.trans_eq (counts_moment μ fall2).symm,path_mimic ha hm.2.2⟩

end Mimics.Quad
