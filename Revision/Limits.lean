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


/-- The common measure is chosen before either the competitor or the shift. -/
def returnedPart (K : Mask a B) (P : Measure Counts) (μ : ProbabilityMeasure Deck)
    (G : Families) (U : ℕ → Traces) (N : ℕ) : Measure Counts :=
  ((part N (G N) (clipped P μ K.profile (G N) (U N) N) :
    Measure Binary.Ω).map Binary.encode)

instance returnedFinite (K : Mask a B) (P : Measure Counts) (μ : ProbabilityMeasure Deck)
    (G : Families) (U : ℕ → Traces) (N : ℕ) :
    IsFiniteMeasure (returnedPart K P μ G U N) := by
  unfold returnedPart
  infer_instance

/-- The two uniform-in-choice ceilings and the eventual mass estimate behind (5.6). -/
theorem window_estimates (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (K : Mask a B) (hμ : Fair μ) (hr : 0 < r)
    (G : Families) (U : ℕ → Traces)
    (ht : ∀ᶠ N in atTop, r ≤ P.real (rawUnion (G N) N) ∧ Tests a B N (G N) (U N)) :
    (∀ T, FixedClass ha B T → Ceiling (returnedPart K P μ G U) T) ∧
    (∀ᶠ N in atTop, survival K*r/2 ≤ (returnedPart K P μ G U N).real univ ∧
      (returnedPart K P μ G U N).real univ ≤ 1) := by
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
  refine ⟨hc,?_⟩
  have h0 := ((tendsto_pow_atTop (by decide : (16:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (5400:ℝ)
  filter_upwards [ht,eventually_ge_atTop 2,hd P ⟨hp.1,hm⟩,
    h0.eventually (gt_mem_nhds (half_pos hpos))] with N h hn hu he
  refine ⟨?_,(ENNReal.toReal_mono (measure_ne_top _ _) (hu univ)).trans probReal_univ.le⟩
  change survival K*r/2 ≤ (D N).real univ
  unfold D
  rw [lim_mass]
  apply le_trans _ (lower_bound K hn hB hp hm hμ h.2)
  change 5400/(N:ℝ)^16 < survival K*r/2 at he
  linarith [mul_le_mul_of_nonneg_left h.1 hz.le]


theorem limsup_ceiling {v : ℕ → ℝ} {b : ℝ} (hn : ∀ n, 0 ≤ v n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, v n ≤ b+ε) : limsup v atTop ≤ b :=
  le_of_forall_pos_le_add fun ε he => limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall hn)) (h ε he)

/-- The three inequalities of (5.6) in the order printed on page 21. -/
theorem equation_5_6 (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (K : Mask a B) (hμ : Fair μ) (hr : 0 < r)
    (G : Families) (U : ℕ → Traces)
    (ht : ∀ᶠ N in atTop, r ≤ P.real (rawUnion (G N) N) ∧ Tests a B N (G N) (U N))
    (hQ : FixedClass ha B Q) (f : Counts → ℝ) (hf : UnitTest f) (j : ℤ) :
    let D := returnedPart K P μ G U
    (limsup (fun N => ∫ x, f (shift j x) ∂D N) atTop ≤ ∫ x, f x ∂Q) ∧
    (limsup (fun N => ∫ x, f x ∂D N) atTop ≤ ∫ x, f x ∂P) ∧
    (survival K*r/2 ≤ liminf (fun N => (D N).real univ) atTop) ∧
    0 < survival K*r/2 := by

  obtain ⟨hc,hb⟩ := window_estimates ha hB hw hp K hμ hr G U ht
  have hP : FixedClass ha B P := ⟨hp.1,sampled_mimic hp ha hw 0⟩
  exact ⟨limsup_ceiling (fun _ => integral_nonneg fun x => hf.lo (shift j x))
     (rotated hc hQ hf j),
    limsup_ceiling (fun _ => integral_nonneg hf.lo) (hc P hP f hf),
    le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ (hb.mono fun _ h => h.2))
      (hb.mono fun _ h => h.1),
    half_pos (mul_pos (show 0 < survival K from exp_pos _) hr)⟩

/-- Reuse the finite inequalities, without a limiting subsequence. -/
theorem unique_from_estimates (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (K : Mask a B) (hμ : Fair μ) (hr : 0 < r)
    (G : Families) (U : ℕ → Traces)
    (ht : ∀ᶠ N in atTop, r ≤ P.real (rawUnion (G N) N) ∧ Tests a B N (G N) (U N)) :
    UniqueZero ha B P := by

  obtain ⟨hc,hb⟩ := window_estimates ha hB hw hp K hμ hr G U ht
  exact finite_unique hp ⟨hp.1,sampled_mimic hp ha hw 0⟩ hc
    (half_pos (mul_pos (show 0 < survival K from exp_pos _) hr)) hb

theorem unique_from_separation (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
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
  exact unique_from_estimates ha hB hw hp K hμ hr G U (ht.mono hgu)

end Mimics.Averaging
