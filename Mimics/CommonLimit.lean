module

public import Mimics.StopWeak

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {μ : ProbabilityMeasure Deck} {N n m k : ℕ} {I S T : Finset ℤ} {D : Finset Slot}
variable {v : ℕ → ℤ → ℝ} {χ : ℤ → ℝ} {A : ℕ → Finset (Finset ℤ)}

open scoped NNReal
variable {r : ℝ} {b : ℕ → Finset ℤ → ℝ}

theorem compact_binary (M : ℕ → FiniteMeasure Binary.Ω)
    (h : ∀ᶠ n in atTop, (M n).mass ≤ 1) :
    ∃ L : FiniteMeasure Binary.Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => M (φ i)) atTop (𝓝 L) := by
  let p (n) := ((M n).mass,(M n).normalize)
  have ht : ∀ᶠ n in atTop, p n ∈ Set.Icc (0:ℝ≥0) 1 ×ˢ Set.univ :=
    h.mono fun i hi => ⟨⟨bot_le,hi⟩,trivial⟩
  obtain ⟨x,_,φ,hφ,hx⟩ :=
    (isCompact_Icc.prod isCompact_univ).tendsto_subseq'
      (x:=p) ht.frequently
  refine ⟨x.1 • x.2.toFiniteMeasure,φ,hφ,?_⟩
  have hc := ((continuous_fst.tendsto _).comp hx).smul
    ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto x.2).comp ((continuous_snd.tendsto _).comp hx))
  exact hc.congr fun i => (M (φ i)).self_eq_mass_smul_normalize.symm

theorem enc_cont : Continuous Binary.encode := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f:=fun b : Bool => if b then (1:ℕ) else 0)).comp
    (continuous_apply i)

theorem weak_push {M : ℕ → FiniteMeasure Binary.Ω} {L : FiniteMeasure Binary.Ω}
    (h : Tendsto M atTop (𝓝 L)) {f : Counts → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ X, f X ∂((M n : Measure Binary.Ω).map Binary.encode)) atTop
      (𝓝 (∫ X, f X ∂((L : Measure Binary.Ω).map Binary.encode))) := by
  simp_rw [integral_map Binary.encode_meas.aemeasurable hf.aestronglyMeasurable]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact (⟨_,hf.comp enc_cont⟩ : ContinuousMap Binary.Ω ℝ))

theorem lim_mass {L : FiniteMeasure Binary.Ω} :
    ((L : Measure Binary.Ω).map Binary.encode).real Set.univ = (L.mass:ℝ) := by
  rw [map_measureReal_apply Binary.encode_meas MeasurableSet.univ,Set.preimage_univ,
    measureReal_def,←FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rfl

theorem dominated_limit [IsProbabilityMeasure Q] (hq : BoundedMeans Q)
    (hμ : Fair μ) (hv : Expanding v) (G : Families)
    {M : ℕ → FiniteMeasure Binary.Ω} {L : FiniteMeasure Binary.Ω}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hL : Tendsto (fun i => M (φ i)) atTop (𝓝 L))
    (hm : ∀ᶠ N in atTop, (M N : Measure Binary.Ω).map Binary.encode ≤ stopped Q μ v (G N) N) :
    (L : Measure Binary.Ω).map Binary.encode ≤ Q := by
  apply continuous_domination
  intro f hf hn hl
  apply le_of_tendsto_of_tendsto (weak_push hL hf)
    ((stop_limit hq hμ hv G hf hn hl).comp hφ.tendsto_atTop)
  filter_upwards [hφ.tendsto_atTop.eventually hm] with i hi
  exact integral_mono_measure hi (ae_of_all _ fun x => hn x) (bounded_int hf hn hl _)

theorem common_limit (ha : 0 < a) (hB : 0 < B) (hμ : Fair μ) (hv : Expanding v)
    (G : Families) (M : ℕ → FiniteMeasure Binary.Ω) 
    (hu : ∀ᶠ n in atTop, (M n).mass ≤ 1)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 r))
    (hl : ∀ᶠ n in atTop, f n ≤ ((M n).mass:ℝ))
    (hm : ∀ Q, FixedClass ha B Q →
      ∀ᶠ N in atTop, (M N : Measure Binary.Ω).map Binary.encode ≤ stopped Q μ v (G N) N) :
    ∃ L : Measure Counts, r ≤ L.real Set.univ ∧ ∀ Q, FixedClass ha B Q → L ≤ Q := by
  obtain ⟨L,φ,hφ,ht⟩ := compact_binary M hu
  refine ⟨(L : Measure Binary.Ω).map Binary.encode,?_,fun Q hq => ?_⟩
  · rw [lim_mass]
    exact le_of_tendsto_of_tendsto (hf.comp hφ.tendsto_atTop) ((NNReal.continuous_coe.tendsto _).comp
      ((FiniteMeasure.continuous_mass.tendsto _).comp ht)) (hφ.tendsto_atTop.eventually hl)
  · let _ := hq.1
    exact dominated_limit (means hB hq.2) hμ hv G hφ ht (hm Q hq)

end Mimics.Endpoint
