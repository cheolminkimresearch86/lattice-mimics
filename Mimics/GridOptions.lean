module

public import Mimics.Lemma31
public import Mimics.CommonFixed
public import Mimics.StrictUnique

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}

open Work2.Model.Config

theorem align_fixed (hm : Mimic B (fixed ha θ Q)) : Mimic B (fixed ha 0 Q) := by
  have he : fixed ha 0 Q = (fixed ha θ Q).map (move (-(a*θ))) := by
    rw [fixed,fixed,Measure.map_map (move _).measurable (embedding_grid ha θ).measurable]
    congr 1
    funext N
    change _ = (grid ha θ N).translate _
    rw [translate_grid,neg_div,mul_div_cancel_left₀ _ ha.ne',add_neg_cancel]
  rw [he]
  exact mimic_move hm _

theorem align_joint (hB : 0 < B) (hj : JointLaw J) (hm : Mimic B (physical ha J))
    (h : Invariant (physical ha J) ∨ ProductPhase J) :
    FixedClass ha B (J.map Prod.snd) := by
  let _ := hj.1
  have hq := Alignment.snd_probability J
  refine ⟨hq,(Measure.isProbabilityMeasure_map_iff
    (embedding_grid ha 0).measurable.aemeasurable).mpr hq,fun r hr => ?_⟩
  exact ((lemma_3_1.2 a B ha hB r hr J hj (fun n hn _ => hm.2 n hn)).2.2.2 h).2

theorem align_product (hB : 0 < B) (hv : Phase ν) (hq : IsProbabilityMeasure Q)
    (hm : Mimic B (physical ha (ν.prod Q))) : FixedClass ha B Q := by
  let _ := hv.1
  have hj : JointLaw (ν.prod Q) := ⟨inferInstance,Measure.quasiMeasurePreserving_fst.ae hv.2⟩
  have ht : ProductPhase (ν.prod Q) := by simp [ProductPhase]
  simpa using align_joint hB hj hm (Or.inr ht)

def UniqueZero (ha : 0 < a) (B : ℝ) (P : Measure Counts) :=
  ∀ Q, FixedClass ha B Q → Q = P

theorem stationary_unique (hB : 0 < B) (hu : UniqueZero ha B P) (hj : JointLaw J)
    (hm : Mimic B (physical ha J)) (hs : Invariant (physical ha J)) :
    J = uniform.prod P := by
  have he := (lemma_3_1.2 a B ha hB 1 zero_lt_one J hj (fun n hn _ => hm.2 n hn)).2.2.1 hs
  rwa [hu _ (align_joint hB hj hm (Or.inl hs))] at he

theorem strict_zero (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hs : threshold P < a*B) : UniqueZero ha B P :=
  fun Q hq => Pattern.strict_unique a B ha hB hw P hp hs 0 Q hq.1 hq.2

theorem common_zero (ha : 0 < a) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hc : ∃ μ : Measure Counts, 0 < μ.real Set.univ ∧ ∀ R, FixedClass ha B R → μ ≤ R) :
    UniqueZero ha B P :=
  fun _ h => Pattern.lemma_6_5 hp hw hc h.1 h.2

end Mimics.Endpoint
