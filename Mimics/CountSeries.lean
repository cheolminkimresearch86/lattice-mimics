module

public import Mimics.TupleMoment

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

open Work2.Model.Config Sampling
variable {r : ℕ} {a C : ℝ} {Q : Measure Counts}

theorem series_io {ι : Type} [Countable ι] {f : ι → Counts → ℂ}
    (hi : ∀ i, Integrable (f i) Q) (hs : Summable fun i => ∫ x, ‖f i x‖ ∂Q) :
    (∀ᵐ x ∂Q, Summable fun i => f i x) ∧ Integrable (fun x => ∑' i, f i x) Q := by
  let F (i : ι) (x : Counts) := ENNReal.ofReal ‖f i x‖
  have hm (i : ι) : AEMeasurable (F i) Q := (hi i).norm.aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ x, ∑' i, F i x ∂Q) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (i : ι) : (∫⁻ x, F i x ∂Q) = ENNReal.ofReal (∫ x, ‖f i x‖ ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i).norm (ae_of_all _ (fun _ => norm_nonneg _))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have ha : ∀ᵐ x ∂Q, Summable fun i => ‖f i x‖ := by
    have hg : AEStronglyMeasurable (fun x => ∑' i, F i x) Q :=
      AEStronglyMeasurable.tsum (f:=F) fun i => (hm i).aestronglyMeasurable
    filter_upwards [ae_lt_top' hg.aemeasurable hfin] with x hx
    simpa only [F,ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hx.ne
  refine ⟨ha.mono fun _ h => h.of_norm, AEStronglyMeasurable.tsum fun i => (hi i).1,
    (hasFiniteIntegral_iff_norm _).mpr <| lt_of_le_of_lt (lintegral_mono_ae ?_) hfin.lt_top⟩
  filter_upwards [ha] with x hx
  exact (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hx)).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hx)

def term (a : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (u : Sites r) (N : Counts) :=
  (multiplicity N u:ℂ) * F (loc a 0 u)

theorem labels (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) (N : Counts)
    (hs : Summable fun u => term a F u N) :
    Summable (fun l : Fin r ↪ (grid ha 0 N).Label => F (fun i => (l i).1)) := by
  classical
  let e := (Equiv.refl (Fin r)).embeddingCongr (labelEquiv ha 0 N)
  let g (l : Fin r ↪ GridLabels N) := ‖F (loc a 0 (SitePattern N l))‖
  let s (u : Sites r) := {l : Fin r ↪ GridLabels N | SitePattern N l = u}
  have hf (u : Sites r) : Finite (s u) := Finite.of_equiv _ (patternEquiv N u).symm
  apply e.summable_iff.mp
  apply Summable.of_norm
  change Summable g
  apply (summable_partition (f:=g) (fun _ => norm_nonneg _) (s:=s)
    (fun l => ⟨SitePattern N l,rfl,fun _ h => Eq.symm h⟩)).mpr
  let ft (u : Sites r) : Fintype (s u) := Fintype.ofFinite _
  refine ⟨fun u => (hasSum_fintype _).summable,hs.norm.congr fun u => ?_⟩
  have hv (l : s u) : g l.val = ‖F (loc a 0 u)‖ := by
    unfold g
    rw [show SitePattern N l.val = u from l.property]
  simp only [tsum_fintype, hv, sum_const, card_univ,← Nat.card_eq_fintype_card, nsmul_eq_mul,
    term,norm_mul,Complex.norm_natCast]
  rw [show Nat.card (s u) = multiplicity N u from pattern_card N u]

theorem term_control (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)
    (hr : 0 < r) (h : Moment Q r C) :
    (∀ u, Integrable (term a F u) Q) ∧ Summable fun u => ∫ N, ‖term a F u N‖ ∂Q := by
  constructor
  · intro u
    simpa only [term,Complex.ofReal_natCast] using!
      ((coeff_bound hr h u).1.ofReal (𝕜:=ℂ)).mul_const (F (loc a 0 u))
  · apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((summable_grid ha 0 F).norm.mul_left ((r:ℝ)*C))
    intro u
    simp only [term,norm_mul,Complex.norm_natCast,integral_mul_const]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (coeff_bound hr h u).2) (norm_nonneg _)

def series (a : ℝ) (Q : Measure Counts) (F : SchwartzMap (Coordinates r) ℂ) :=
  ∑' u, (coeff Q u:ℂ) * F (loc a 0 u)

theorem series_eq (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)
    (hr : 0 < r) (h : Moment Q r C) :
    (∀ᵐ X ∂fixed ha 0 Q, Summable (fun l : Fin r ↪ X.Label => F (fun i => (l i).1))) ∧
    Integrable (fun X => X.factorialSum F) (fixed ha 0 Q) ∧
    (∫ X, X.factorialSum F ∂fixed ha 0 Q) = series a Q F := by
  obtain ⟨hi,hs⟩ := term_control ha F hr h
  obtain ⟨hx,hg⟩ := series_io hi hs
  have he : (fun N => ∑' u, term a F u N) =ᵐ[Q] (fun N => (grid ha 0 N).factorialSum F) := by
    filter_upwards [hx] with N hn
    have hh := factorial_grouped ha 0 N F (labels ha F N hn)
    simp only [nsmul_eq_mul] at hh
    exact hh.tsum_eq
  refine ⟨(embedding_grid ha 0).ae_map_iff.mpr (hx.mono (fun N hn => labels ha F N hn)),
    (embedding_grid ha 0).integrable_map_iff.mpr (hg.congr he),?_⟩
  rw [fixed,(embedding_grid ha 0).integral_map,←integral_congr_ae he,
    ← (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq,series]
  refine tsum_congr fun u => ?_
  simp only [term,integral_mul_const,coeff,←integral_complex_ofReal,Complex.ofReal_natCast]

end Mimics.Stability
