module

public import Mimics.FirstGap
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section
namespace Mimics.Parity
open Mimics.Gaps Mimics.Cover MeasureTheory Filter Topology
variable {a : ℝ} {P : Measure Counts}

theorem obs_int [IsProbabilityMeasure P] (f : List Bool → ℝ) (n : ℕ) :
    Integrable (fun N => f (configWord N n)) P := by
  have h := integrable_local (P := P) (sites n) (fun t => f (read n t))
  simp_rw [read_eq] at h
  exact h

theorem preserve_one (hp : Sampled a P) : MeasurePreserving (shift 1) P P :=
  ⟨(translateIndices 1).measurable,Binary.reference_stationary hp 1⟩

theorem gap_meas (d : ℕ) : MeasurableSet (gap (d+1)) := by
  have he : gap (d+1) = {N : Counts | N 0 = 1} ∩ (shift 1 ⁻¹' run d) :=
    Set.ext fun N => gap_run N d
  rw [he]
  exact (measurable_pi_apply (0:ℤ) (measurableSet_singleton (1:ℕ))).inter
    ((translateIndices 1).measurable (run_meas d))

theorem bonus_int [IsProbabilityMeasure P] (d : ℕ) : Integrable (bonus d) P := by
  unfold bonus
  by_cases h : Odd d
  · simp [h]
  · simp only [h,ite_false]
    exact (integrable_const _).indicator (gap_meas d)

theorem mean_bonus (P : Measure Counts) (d : ℕ) :
    (∫ N, bonus d N ∂P) = select (fun i => ¬Odd i) (p P) d := by
  by_cases h : Odd d
  · simp [bonus,h,select]
  · simp only [bonus,h,select,ite_true,ite_false,not_false_eq_true]
    rw [integral_indicator_const 1 (gap_meas d),smul_eq_mul,mul_one]
    rfl

theorem mean_size (hp : Sampled a P) (n : ℕ) : (∫ N, size n N ∂P) = n*a := by
  let _ := hp.1
  induction n with
  | zero => simp [size,configWord,word]
  | succ n ih =>
    have ht : Integrable (size n) P := obs_int (fun l => l.length) n
    have h1 : Integrable (fun N => size n (shift 1 N)) P :=
      (preserve_one hp).integrable_comp_of_integrable ht
    simp_rw [size_step]
    rw [integral_add h1 ((integrable_const _).indicator (run_meas 0)),
      (preserve_one hp).integral_comp (translateIndices 1).measurableEmbedding,
      integral_indicator_const 1 (run_meas 0),smul_eq_mul,mul_one,ih,
      show P.real (run 0) = a from b_zero hp,Nat.cast_succ]
    ring

theorem mean_step (hp : Sampled a P) (n : ℕ) :
    (∫ N, score (n+1) N ∂P) - (∫ N, score n N ∂P) =
    ∑ d ∈ Finset.range n, select (fun j => ¬ Odd j) (p P) d := by
  let _ := hp.1
  have hr : Integrable (score n) P := obs_int (fun l => line l) n
  have h1 : Integrable (fun N => score n (shift 1 N)) P :=
    (preserve_one hp).integrable_comp_of_integrable hr
  have he : (fun N => score (n+1) N) =ᵐ[P]
      fun N => score n (shift 1 N) + ∑ j ∈ Finset.range n, bonus j N :=
    hp.2.1.mono fun _ h => score_step h n
  rw [integral_congr_ae he,integral_add h1
      (integrable_finsetSum _ (fun d _ => bonus_int d)),
    (preserve_one hp).integral_comp (translateIndices 1).measurableEmbedding,
    integral_finsetSum _ (fun d _ => bonus_int d),add_sub_cancel_left]
  exact Finset.sum_congr rfl fun d _ => mean_bonus P d

theorem mean_limit (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ N, score n N ∂P) atTop (𝓝 (rho P)) := by
  let g (n : ℕ) := ∫ N, score n N ∂P
  have ht : Tendsto (fun n => g (n+1)-g n) atTop (𝓝 (rho P)) := by
    rw [rho_expansion ha hp]
    exact (select_sum _ (p_mass ha hp).summable).hasSum.tendsto_sum_nat.congr'
      (Eventually.of_forall fun n => (mean_step hp n).symm)
  have h0 : g 0 = 0 := by simp [g,score,configWord,word,line,steps_nil,edge]
  simpa only [Finset.sum_range_sub,h0,sub_zero,smul_eq_mul] using ht.cesaro_smul

end Mimics.Parity
