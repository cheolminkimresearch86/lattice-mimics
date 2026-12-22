module

public import Mimics.PathFace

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

def pool (ha : 0 < a) (B : ℝ) :=
  {μ : ProbabilityMeasure Path3 | (∀ k, μ.map (roll k) = μ) ∧ Identities ha B μ}

theorem complex_cont {f : Path3 → ℂ} (hf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure Path3 => ∫ X, f X ∂(μ : Measure Path3)) := by
  let g := BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : ContinuousMap Path3 ℂ)
  rw [continuous_iff_continuousAt]
  exact fun μ => (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (show Tendsto (fun x => x) (𝓝 μ) (𝓝 μ) from tendsto_id) g

theorem pool_closed (ha : 0 < a) (B : ℝ) : IsClosed (pool ha B) := by
  unfold pool Identities
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (ProbabilityMeasure.continuous_map (roll_cont k))
      continuous_id
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_iInter fun F => isClosed_iInter fun _ =>
        isClosed_eq (complex_cont (path_cont ha θ F)) continuous_const

def ExtremeLaw (S : Set (ProbabilityMeasure Path3)) (μ : ProbabilityMeasure Path3) :=
  μ ∈ S ∧ ∀ ν ∈ S, ∀ κ ∈ S, Splits μ ν κ → μ = ν

theorem max_contact (h : IsClosed S) (hp : ∃ ν ∈ S, 0 < moment0 fall2 ν) :
    ∃ μ, ExtremeLaw S μ ∧ 0 < moment0 fall2 μ ∧ ∀ ν ∈ S, moment0 fall2 ν ≤ moment0 fall2 μ := by
  let f : Path3 → ℝ := fun X => fall2 (readPath X 0)
  have hf : Continuous f := (continuous_of_discreteTopology (f:=fall2)).comp ((continuous_apply 0).comp read_cont)
  obtain ⟨η,hη,hh⟩ := hp
  obtain ⟨U,hu,_,hmax⟩ := max_face (top_face h ⟨η,hη⟩) hf
  obtain ⟨T,hT,ht⟩ := minimal_face hu
  obtain ⟨μ,hm⟩ := ht.1.live
  exact ⟨μ,⟨ht.1.sub hm,fun ν hn κ hk hx =>
    face_eq ht hm (ht.1.stays hm hn hk hx).1⟩,
    hh.trans_le (hmax μ (hT hm) η hη),hmax μ (hT hm)⟩

theorem pool_max {P : Measure Counts} (ha : 0 < a) (ha' : a < 1) (hB : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ μ, ExtremeLaw (pool ha B) μ ∧ 0 < moment0 fall2 μ ∧
      ∀ ν ∈ pool ha B, moment0 fall2 ν ≤ moment0 fall2 μ := by
  obtain ⟨μ,hμ,he⟩ := stable_positive ha ha' hB hp h
  exact max_contact (pool_closed ha B) ⟨μ,⟨hμ.1,hμ.2.2⟩,he⟩

end Mimics.Quad
