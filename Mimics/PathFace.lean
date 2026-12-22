module

public import Mimics.PathMimic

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
variable {μ ν κ : ProbabilityMeasure Path3} {S T : Set (ProbabilityMeasure Path3)}

def av (f : Path3 → ℝ) (μ : ProbabilityMeasure Path3) :=
  ∫ X, f X ∂(μ : Measure Path3)
theorem av_cont {f : Path3 → ℝ} (hf : Continuous f) : Continuous (av f) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨_,hf⟩ : ContinuousMap Path3 ℝ)

def Splits (μ ν κ : ProbabilityMeasure Path3) :=
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p + q = 1 ∧
    ∀ f : Path3 → ℝ, Continuous f → av f μ = p * av f ν + q * av f κ

structure ClosedFace (S T : Set (ProbabilityMeasure Path3)) : Prop where
  sub : T ⊆ S
  closed : IsClosed T
  live : T.Nonempty
  stays : ∀ {μ ν κ}, μ ∈ T → ν ∈ S → κ ∈ S → Splits μ ν κ → ν ∈ T ∧ κ ∈ T

theorem top_face (h : IsClosed S) (hne : S.Nonempty) : ClosedFace S S :=
  ⟨Set.Subset.rfl,h,hne,fun _ hn hk _ => ⟨hn,hk⟩⟩

theorem max_face (h : ClosedFace S T) {f : Path3 → ℝ} (hf : Continuous f) :
    ∃ U, ClosedFace S U ∧ U ⊆ T ∧ ∀ μ ∈ U, ∀ ν ∈ T, av f ν ≤ av f μ := by
  obtain ⟨z,hz,hmax⟩ := h.closed.isCompact.exists_isMaxOn h.live (av_cont hf).continuousOn
  let U := T ∩ {μ | av f μ = av f z}
  have hu : ClosedFace S U := by
    refine ⟨fun _ hx => h.sub hx.1,h.closed.inter (isClosed_eq (av_cont hf) continuous_const),
      ⟨z,hz,rfl⟩,?_⟩
    intro μ ν κ hm hn hk hs
    obtain ⟨hn',hk'⟩ := h.stays hm.1 hn hk hs
    obtain ⟨p,q,hp,hq,he,hv⟩ := hs
    have hl : av f ν ≤ av f z := hmax hn'
    have hr : av f κ ≤ av f z := hmax hk'
    have h0 : av f z = p * av f ν + q * av f κ :=
      (show av f μ = av f z from hm.2).symm.trans (hv f hf)
    have hh : p * av f z + q * av f z = av f z := by rw [←add_mul,he,one_mul]
    refine ⟨⟨hn',hl.antisymm ?_⟩,⟨hk',hr.antisymm ?_⟩⟩
    · apply le_of_mul_le_mul_left _ hp
      linarith [mul_le_mul_of_nonneg_left hr hq.le]
    · apply le_of_mul_le_mul_left _ hq
      linarith [mul_le_mul_of_nonneg_left hl hp.le]
  refine ⟨U,hu,Set.inter_subset_left,fun μ hm ν hn => ?_⟩
  exact (show av f ν ≤ av f z from hmax hn).trans_eq hm.2.symm

theorem minimal_face (h : ClosedFace S T) :
    ∃ U, U ⊆ T ∧ Minimal (ClosedFace S) U := by
  apply zorn_superset_nonempty {U | ClosedFace S U} _ T h
  intro D hD hc hn
  have h1 (U) (hu : U ∈ D) : ClosedFace S U := hD hu
  have : Nonempty D := hn.to_subtype
  have hc' : IsChain (· ⊇ ·) D := hc.symm
  have he := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    hc'.directedOn (fun U hu => (h1 U hu).live) (fun U hu => (h1 U hu).closed.isCompact)
    (fun U hu => (h1 U hu).closed)
  obtain ⟨U,hu⟩ := hn
  refine ⟨⋂₀ D,?_,fun V hv => Set.sInter_subset_of_mem hv⟩
  refine ⟨(Set.sInter_subset_of_mem hu).trans (h1 U hu).sub,
    isClosed_sInter fun V hv => (h1 V hv).closed,he,?_⟩
  intro μ ν κ hm hv hk hs
  have hx (V) (hV : V ∈ D) := (h1 V hV).stays (Set.mem_sInter.mp hm V hV) hv hk hs
  exact ⟨Set.mem_sInter.mpr fun V hV => (hx V hV).1, Set.mem_sInter.mpr fun V hV => (hx V hV).2⟩

theorem face_eq (h : Minimal (ClosedFace S) T) (hm : μ ∈ T) (hn : ν ∈ T) : μ = ν := by
  have he (f : Path3 → ℝ) (hf : Continuous f) : av f μ = av f ν := by
    obtain ⟨U,hu,ht,hv⟩ := max_face h.1 hf
    have hh := h.2 hu ht
    exact le_antisymm (hv ν (hh hn) μ hm) (hv μ (hh hm) ν hn)
  have ht : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    change Tendsto (fun _ : ℕ => av f μ) atTop (𝓝 (av f ν))
    rw [he f f.continuous]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Mimics.Quad
