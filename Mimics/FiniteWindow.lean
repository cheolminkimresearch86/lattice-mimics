module

public import Mimics.FiniteDomination
public import Mimics.DyadicEndpoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
open scoped ENNReal
namespace Mimics.Averaging
open Endpoint Pattern
set_option maxHeartbeats 1300000
variable {a B r : ℝ} {ha : 0 < a} {P Q : Measure Counts}
variable {μ : ProbabilityMeasure Deck}

/-- The old common-part lemma follows too, by taking a constant sequence. -/
theorem common_finite (hp : Sampled a P) (hw : a*(1+B) ≤ 1)
    (hc : ∃ m : Measure Counts, 0 < m.real univ ∧ ∀ T, FixedClass ha B T → m ≤ T) :
    UniqueZero ha B P := by
  let _ := hp.1
  have hr : FixedClass ha B P := ⟨hp.1,sampled_mimic hp ha hw 0⟩
  obtain ⟨m,hm,hd⟩ := hc
  let _ : IsFiniteMeasure m := ⟨(hd P hr univ).trans_lt (measure_lt_top P _)⟩
  refine finite_unique (D:=fun _ => m) hp hr ?_ hm
    (Eventually.of_forall fun _ => ⟨le_rfl,(ENNReal.toReal_mono (measure_ne_top P _) (hd P hr univ)).trans probReal_univ.le⟩)
  intro T hT f hf ε he
  let _ := hT.1
  exact Eventually.of_forall fun _ =>
    (integral_mono_measure (hd T hT) (ae_of_all _ hf.lo) (hf.int T)).trans
      (le_add_of_nonneg_right he.le)

theorem from_windows (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (K : Mask a B) (hμ : Fair μ) (hr : 0 < r)
    (G : Families) (U : ℕ → Traces)
    (ht : ∀ᶠ N in atTop, r ≤ P.real (rawUnion (G N) N) ∧ Tests a B N (G N) (U N)) :
    UniqueZero ha B P := by
  let _ := hp.1
  have hm := sampled_mimic hp ha hw 0
  let M (N : ℕ) := part N (G N) (clipped P μ K.profile (G N) (U N) N)
  let D (N : ℕ) := (M N : Measure Binary.Ω).map Binary.encode
  have hd (T : Measure Counts) (hT : FixedClass ha B T) :
      ∀ᶠ N in atTop, D N ≤ stopped T μ K.profile (G N) N := by
    let _ := hT.1
    filter_upwards [eventually_ge_atTop 2,ht] with N hN h
    exact part_le (fun _ hn _ hs => clipped_le K hN hB hm hT.2 hμ h.2 hn hs)
  have hc (T : Measure Counts) (hT : FixedClass ha B T) : Ceiling D T := by
    let _ := hT.1
    intro f hf ε he
    have hu := stop_limit (means hB hT.2) hμ (K.valid ha) G hf.cont hf.lo hf.hi
    filter_upwards [hd T hT,hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with N hn hx
    exact (integral_mono_measure hn (ae_of_all _ hf.lo) (hf.int _)).trans hx.le
  have hz : 0 < survival K := exp_pos _
  have hpos := mul_pos hz hr
  refine finite_unique hp ⟨hp.1,hm⟩ hc (half_pos hpos) ?_
  have h0 := ((tendsto_pow_atTop (by decide : (16:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (5400:ℝ)
  filter_upwards [ht,eventually_ge_atTop 2,hd P ⟨hp.1,hm⟩,
    h0.eventually (gt_mem_nhds (half_pos hpos))] with N h hn hu he
  refine ⟨?_,(ENNReal.toReal_mono (measure_ne_top _ _) (hu univ)).trans probReal_univ.le⟩
  unfold D
  rw [lim_mass]
  apply le_trans _ (lower_bound K hn hB hp hm hμ h.2)
  change 5400/(N:ℝ)^16 < survival K*r/2 at he
  linarith [mul_le_mul_of_nonneg_left h.1 hz.le]

theorem from_masks (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hs : Separates a B P) : UniqueZero ha B P := by
  classical
  obtain ⟨r,hr,ht⟩ := hs
  obtain ⟨K⟩ := mask_exists ha hB
  obtain ⟨μ,hμ⟩ := fair_exists
  have h (N : ℕ) : ∃ A F, (∃ A F, r ≤ P.real (rawUnion A N) ∧ Tests a B N A F) →
      r ≤ P.real (rawUnion A N) ∧ Tests a B N A F := by
    by_cases h : ∃ A F, r ≤ P.real (rawUnion A N) ∧ Tests a B N A F
    · obtain ⟨A,F,hh⟩ := h
      exact ⟨A,F,fun _ => hh⟩
    · exact ⟨fun _ => ∅,fun _ _ _ => 0,fun hh => (h hh).elim⟩
  choose G U hgu using h
  exact from_windows ha hB hw hp K hμ hr G U (ht.mono hgu)

end Mimics.Averaging

namespace Mimics
theorem theorem_C_finite : TheoremC :=
  Endpoint.reduce_equality.mpr fun _ _ ha hb hw _ hp he =>
    Averaging.from_masks ha hb hw hp (Endpoint.proposition_6_1_dyadic ha hb hw hp he)
end Mimics
