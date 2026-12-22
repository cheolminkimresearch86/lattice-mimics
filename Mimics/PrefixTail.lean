module

public import Mimics.MaskFailure
public import Mimics.GoodTail
public import Mimics.UniformTail
public import Mimics.MeanError

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}


open Parity Cover Gaps

def rare (P : Measure Counts) (n : ℕ) (u : ℝ) :=
  {X : Counts | u+1 < |score n X - n * rho P|}

theorem measurable_score (n : ℕ) : Measurable (score n) := by
  have h : Measurable (observe (sites n)) := by
    intro s _
    rw [show observe (sites n) ⁻¹' s = ⋃ i ∈ s, {X | observe (sites n) X = i} by ext;simp]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => observe_meas _ i
  have he : score n = (fun S => (line (Parity.read n S):ℝ)) ∘ observe (sites n) := by
    funext X; simp [read_eq,score]
  rw [he]
  exact (measurable_of_countable _).comp h

theorem rare_meas (P : Measure Counts) (n : ℕ) (u : ℝ) :
    MeasurableSet (rare P n u) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_score n).sub measurable_const))

theorem rare_bound (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    P.real (rare P n u) ≤ 2 * Real.exp (-(u^2) / (8*n)) := by
  let _ := hp.1
  have h0 : 0 < ∑ _ : Fin n, (2:ℝ)^2 := by simp;positivity
  have h := Cover.local_tail ha hp (sites_inj n) (Quad.score_lip line sublist_line n) h0 hu
  simp only [read_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [show 2*((n:ℝ)*2^2) = 8*n by ring] at h
  apply le_trans (measureReal_mono ?_) h
  intro X hx
  change u+1 < |score n X - n*rho P| at hx
  change u < |score n X - Frequency.mean P n|
  have ht := Frequency.mean_error ⟨hp.1,hp.2.1,Binary.reference_stationary hp 1⟩ n
  rw [lt_abs] at hx ⊢
  rcases hx with h1|h1
  · left;linarith [ht.1]
  · right;linarith [ht.2]

def noise (P : Measure Counts) (R M : ℕ) (u : ℝ) :=
  ⋃ j ∈ range M, (shift (-(R:ℤ))) ⁻¹' rare P (j+1) u

theorem noise_meas (P : Measure Counts) (R M : ℕ) (u : ℝ) : MeasurableSet (noise P R M u) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (rare_meas _ _ _).preimage (translateIndices _).measurable

theorem noise_bound (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (R M : ℕ) {u : ℝ} (hu : 0 < u) :
    P.real (noise P R M u) ≤ M * (2 * Real.exp (-(u^2) / (8*M))) := by
  let _ := hp.1
  apply (measureReal_biUnion_finset_le (range M)
    (fun j => (shift (-(R:ℤ))) ⁻¹' rare P (j+1) u)).trans
  apply le_trans _ (show (∑ _ ∈ range M, 2 * Real.exp (-(u^2) / (8*M))) ≤ _ by simp)
  refine sum_le_sum fun j hj => ?_
  rw [←map_measureReal_apply (show Measurable (shift (-(R:ℤ))) from
    (translateIndices _).measurable) (rare_meas P (j+1) u),
    Binary.reference_stationary hp]
  apply (rare_bound ha hp (Nat.succ_pos j) hu).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.exp_le_exp.mpr
  rw [neg_div,neg_div,neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_iff.mpr (mem_range.mp hj))
    (by norm_num)

end Mimics.Pattern
