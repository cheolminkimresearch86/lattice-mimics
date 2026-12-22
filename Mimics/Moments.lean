module

public import Mimics.Envelope
public import Mimics.Counts

@[expose] public section
/-! Paper I (2.1), at a single positive order. Adapted from W17 W8CellMoment.
The estimate uses AtOrder only for one actual nonnegative test per interval.
The law need not be supported on a lattice. -/
noncomputable section
open MeasureTheory Set Work2.Model
open scoped ENNReal
namespace Mimics
variable {B R : ℝ} {X : Measure Config}

theorem falling_le_test (g : Envelope B R) (C : Config) (s t : ℝ)
    (ht : t-s ≤ R) (n : ℕ)
    (hs : Summable (fun l : Fin (n+1) ↪ C.Label => g.test s n (fun i => (l i).1))) :
    falling s t (n+1) C ≤ (C.factorialSum (g.test s n)).re := by
  let L := ↥(labelsIn C s t)
  let e (l : Fin (n+1) ↪ L) : Fin (n+1) ↪ C.Label := l.trans (Function.Embedding.subtype _)
  have he : Function.Injective e := by
    intro a b hab
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    exact DFunLike.congr_fun hab i
  have hk (l : Fin (n+1) ↪ L) : 1 ≤ ∏ i, g.w ((e l i).1 - s) := by
    calc
      1 = ∏ _ : Fin (n+1), (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (by intros; norm_num) (fun i _ => ?_)
    have h : (e l i).1 ∈ Icc s t := (labelsIn_mem C s t _).mp (l i).2
    apply g.cover
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2]
  have ha : Summable (fun l : Fin (n+1) ↪ C.Label => ∏ i, g.w ((l i).1 - s)) := by
    apply Complex.summable_ofReal.mp
    simpa only [Envelope.test_apply] using! hs
  have hb := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin (n+1) ↪ L => (1:ℝ))
      (g := fun l : Fin (n+1) ↪ C.Label => ∏ i, g.w ((l i).1 - s)) e he
      (fun l _ => Finset.prod_nonneg fun i _ => g.nn _) hk (hasSum_fintype _).summable ha
  unfold Config.factorialSum
  simp_rw [Envelope.test_apply, ← Complex.ofReal_tsum, Complex.ofReal_re]
  simpa [tsum_fintype,L,Fintype.card_embedding_eq,falling,localN] using! hb

/-- Exact L¹ constant. The integration interval can be translated arbitrarily. -/
theorem factorial_moment {r : ℕ} (hr : 0 < r) (h : AtOrder B X r)
    (g : Envelope B R) (s t : ℝ) (ht : t-s ≤ R) :
    Integrable (falling s t r) X ∧ (∫ C, falling s t r C ∂X) ≤ g.mass^r := by
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨hs,hi,he⟩ := h _ (g.test_box s n)
    have hb : ∀ᵐ C ∂X, falling s t (n+1) C ≤ (C.factorialSum (g.test s n)).re := by
      filter_upwards [hs] with C hC
      exact falling_le_test g C s t ht n hC
    have hInt : Integrable (falling s t (n+1)) X := by
      apply hi.re.mono' (measurable_falling _ _ _).aestronglyMeasurable
      filter_upwards [hb] with C hC
      rw [Real.norm_of_nonneg (by unfold falling; positivity : 0 ≤ falling s t (n+1) C)]
      exact hC
    refine ⟨hInt, (integral_mono_ae hInt hi.re hb).trans ?_⟩
    rw [integral_re hi, he]
    exact g.reference s n

def momentCap (g : Envelope B R) (r : ℕ) : ℝ :=
  (2*(r:ℝ))^r + 2^r*g.mass^r

theorem ordinary_moment [IsProbabilityMeasure X] {r : ℕ} (hr : 0 < r)
    (h : AtOrder B X r) (g : Envelope B R) (s t : ℝ) (ht : t-s ≤ R) :
    Integrable (fun C : Config => (C.realCount (Icc s t))^r) X ∧
    (∫ C, (C.realCount (Icc s t))^r ∂X) ≤ momentCap g r := by
  obtain ⟨hi,hu⟩ := factorial_moment hr h g s t ht
  have H := (integrable_const (μ := X) ((2*(r:ℝ))^r)).add (hi.const_mul (2^r : ℝ))
  have hb (C : Config) : (C.realCount (Icc s t))^r ≤
      (2*(r:ℝ))^r + 2^r * falling s t r C := by
    rw [realCount_localN]
    exact power_le_falling _ _
  have hI : Integrable (fun C : Config => (C.realCount (Icc s t))^r) X := by
    apply H.mono' ((Config.measurable_realCount measurableSet_Icc).pow_const _).aestronglyMeasurable
    filter_upwards with C
    rw [Real.norm_of_nonneg (pow_nonneg (by unfold Config.realCount; exact ENNReal.toReal_nonneg) _)]
    exact hb C
  refine ⟨hI, (integral_mono hI H hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, momentCap]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity))

theorem local_moments [IsProbabilityMeasure X] {r : ℕ}
    (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r) : LocalMoment X id r := by
  intro s t
  obtain ⟨_,g,_⟩ := envelope_exists hB (t-s)
  exact (ordinary_moment hr h g s t le_rfl).1

theorem moment_lintegral [IsProbabilityMeasure X] {r : ℕ} (hr : 0 < r)
    (h : AtOrder B X r) (g : Envelope B R) (s t : ℝ) (ht : t-s ≤ R) :
    (∫⁻ C : Config, (C.count (Icc s t))^r ∂X) ≤ ENNReal.ofReal (momentCap g r) := by
  obtain ⟨hi,hb⟩ := ordinary_moment hr h g s t ht
  apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ =>
    pow_nonneg ENNReal.toReal_nonneg _))]
  apply lintegral_mono
  intro C
  simp only [Config.realCount, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (C.count_Icc_ne_top _ _), le_refl]

end Mimics
