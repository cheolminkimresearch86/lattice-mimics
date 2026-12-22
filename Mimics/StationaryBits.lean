module

public import Mimics.ParityMean
public import Mimics.Thinning

@[expose] public section
noncomputable section
namespace Mimics.Frequency
open MeasureTheory Filter Topology Mimics.Gaps Mimics.Parity Mimics.Binary
variable {P : Measure Counts}

open Set

structure StationaryBits (P : Measure Counts) : Prop where
  pr : IsProbabilityMeasure P
  bin : ∀ᵐ N ∂P, ∀ j, N j ≤ 1
  stat : P.map (shift 1) = P

theorem StationaryBits.preserve (h : StationaryBits P) :
    MeasurePreserving (shift 1) P P :=
  ⟨(translateIndices 1).measurable,h.stat⟩

theorem of_bits {Q : Measure Ω} (hq : IsProbabilityMeasure Q) (hs : Q.map (move 1) = Q) :
    StationaryBits (Q.map encode) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr hq, ?_, ?_⟩
  · apply ae_map_iff encode_meas.aemeasurable (by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (measurable_pi_apply j) measurable_const) |>.mpr
    exact Filter.Eventually.of_forall fun x j => by unfold encode; split <;> simp
  · have hm : Measurable (shift 1) := (translateIndices 1).measurable
    rw [Measure.map_map hm encode_meas,
      show shift 1 ∘ encode = encode ∘ move 1 from rfl,
      ← Measure.map_map encode_meas (move_meas 1),hs]

theorem vac_zero (hp : StationaryBits P) : V P 0 = 1 := by
  have h : vac 0 = univ := by
    ext N
    simp only [vac, mem_ofPred_eq, mem_univ, iff_true]
    intro j hj hj'
    omega
  let _ := hp.pr
  simp [V,h,Measure.real]

theorem b_eq (hp : StationaryBits P) (n : ℕ) : b P n = V P n - V P (n+1) := by
  let _ := hp.pr
  have he : run n =ᵐ[P] (vac n \ vac (n+1)) := by
    filter_upwards [hp.bin] with N hN
    constructor
    · rintro ⟨h,he⟩
      exact ⟨h, fun hv => by have := hv n (by omega) (by omega); omega⟩
    · rintro ⟨h,ht⟩
      refine ⟨h, ?_⟩
      by_contra hn
      apply ht
      intro j hj hj'
      rcases lt_or_eq_of_le (show j ≤ n by omega) with hl|rfl
      · exact h j hj hl
      · have := hN n
        omega
  have hs : vac (n+1) ⊆ vac n := fun _ h j hj hj' => h j hj (by omega)
  exact (measureReal_congr he).trans (measureReal_sdiff hs (vac_meas _))

theorem p_eq (hp : StationaryBits P) (n : ℕ) : p P n = b P n - b P (n+1) := by
  let _ := hp.pr
  have hs : run (n+1) ⊆ shift 1 ⁻¹' run n := by
    rintro N ⟨hv,h1⟩
    exact (shifted_run _ _).mpr ⟨h1,fun j hj hk => hv j hj.le hk⟩
  have he : gap (n+1) =ᵐ[P] (shift 1 ⁻¹' run n \ run (n+1)) := by
    filter_upwards [hp.bin] with N hN
    simp only [Set.mem_sdiff,Set.mem_preimage,shifted_run]
    constructor
    · rintro ⟨h0,h1,hv⟩
      exact ⟨⟨h1,hv⟩,fun h => by have := h.1 0 le_rfl (by omega); omega⟩
    · rintro ⟨⟨h1,hv⟩,hn⟩
      refine ⟨?_,h1,hv⟩
      by_contra ht
      refine hn ⟨?_,h1⟩
      intro j hj hk
      rcases hj.eq_or_lt with rfl|hl
      · have := hN 0
        omega
      · exact hv j hl hk
  have hm : Measurable (shift 1) := (translateIndices 1).measurable
  unfold p b
  rw [measureReal_congr he, measureReal_sdiff hs (run_meas _),
    ← map_measureReal_apply hm (run_meas n),hp.stat]

theorem mean_size (hp : StationaryBits P) (n : ℕ) : (∫ N, size n N ∂P) = n*b P 0 := by
  let _ := hp.pr
  induction n with
  | zero => simp [size,configWord,word]
  | succ n ih =>
    have ht : Integrable (size n) P := obs_int (fun l => l.length) n
    have h1 : Integrable (fun N => size n (shift 1 N)) P :=
      (hp.preserve).integrable_comp_of_integrable ht
    simp_rw [size_step]
    rw [integral_add h1 ((integrable_const _).indicator (run_meas 0)),
      (hp.preserve).integral_comp (translateIndices 1).measurableEmbedding,
      integral_indicator_const 1 (run_meas 0),smul_eq_mul,mul_one,ih,
      show P.real (run 0) = b P 0 from (rfl : P.real (run 0) = b P 0),Nat.cast_succ]
    ring

theorem mean_step (hp : StationaryBits P) (n : ℕ) :
    (∫ N, score (n+1) N ∂P) - (∫ N, score n N ∂P) =
    ∑ d ∈ Finset.range n, select (fun j => ¬ Odd j) (p P) d := by
  let _ := hp.pr
  have hr : Integrable (score n) P := obs_int (fun l => line l) n
  have h1 : Integrable (fun N => score n (shift 1 N)) P :=
    (hp.preserve).integrable_comp_of_integrable hr
  have he : (fun N => score (n+1) N) =ᵐ[P]
      fun N => score n (shift 1 N) + ∑ j ∈ Finset.range n, bonus j N :=
    hp.bin.mono fun _ h => score_step h n
  rw [integral_congr_ae he,integral_add h1
      (integrable_finsetSum _ (fun d _ => bonus_int d)),
    (hp.preserve).integral_comp (translateIndices 1).measurableEmbedding,
    integral_finsetSum _ (fun d _ => bonus_int d),add_sub_cancel_left]
  exact Finset.sum_congr rfl fun d _ => mean_bonus P d

end Mimics.Frequency
