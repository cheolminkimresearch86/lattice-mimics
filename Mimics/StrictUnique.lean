module

public import Mimics.StrictMargin
public import Mimics.CylinderEquality

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}
open Real Mimics.Cycle
open Quad (block block_turn block_add forward sn)
variable {E : ℝ} {T : Finset (Fin M)} {z : ℕ → ℕ}
variable {t : ℕ} {x y : ℝ} {i j : ℤ}

theorem strict_test (ha : 0 < a) (ht : 110000 ≤ t) (hs : S ∈ targets P t)
    (hu : bandCost t S < a*B) (θ : ℝ) :
    WindowTest a θ B (length t) (win (length t)) S (fun i => separator t S i) := by
  have hp : 1 ≤ t := by omega
  have hw := (typical_iff.mp hs).1
  exact ⟨separator_band ha hp hu θ,hw,separator_nn hp S,fun _ => separator_pos hp hw,
    fun _ h => separator_zero (on_core hp h),fun _ hj _ => separator_tail ht hs hj⟩

theorem strict_windows (ha : a ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B) (hp : Sampled a P)
    (hs : threshold P < a*B) (θ : ℝ) (hμ : Fair μ) :
    Nonempty (Windows a θ B P μ) := by
  obtain ⟨K⟩ := mask_exists ha.1 hB
  refine ⟨{
    scale := fun t => length t
    top := length_top
    v := fun t => K.profile (cutN t)
    prob := fun _ => (K.valid ha.1).prob _
    full := fun i => ((K.valid ha.1).full i).comp cut_top
    band := Eventually.of_forall fun _ => K.trace θ _
    domain := fun t => win (length t)
    mesh := (eventually_ge_atTop 2).mono fun _ ht => stage_mesh ht
    family := targets P
    tests := ?_
    high := high_probability ha hp K hμ
  }⟩
  filter_upwards [eventual_budget hs] with t h S hS
  exact ⟨_,strict_test ha.1 h.1 hS (h.2 S hS) θ⟩

/-- The strict branch of Theorem C(i), including every real fixed offset. -/
theorem strict_unique (a B : ℝ) (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (P : Measure Counts) (hp : Sampled a P) (hs : threshold P < a*B)
    (θ : ℝ) (Q : Measure Counts) (hq : IsProbabilityMeasure Q)
    (hm : Mimic B (fixed ha θ Q)) : Q = P := by
  have hc : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  obtain ⟨μ,hμ⟩ := fair_exists
  obtain ⟨w⟩ := strict_windows hc hB hp hs θ hμ
  exact windows_unique hB hw hp hm hμ w

end Mimics.Pattern
