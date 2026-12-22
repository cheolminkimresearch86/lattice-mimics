module

public import Mimics.TraceFourier
public import Mimics.Bridges

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open scoped ContDiff
variable {r : ℕ} {F : Test r}

def total (ξ : Coordinates r) : ℝ := ∑ i, ξ i

def KTest (F : Test r) : Prop :=
  ∀ ξ ∈ tsupport (fourier F), total ξ ≠ 0 ∨ ∑ i, |ξ i| < 2

def Agrees (X : Measure Config) (F : Test r) : Prop :=
  (∫ C, C.factorialSum F ∂X) = ∫ x, F x * (sineDensity x:ℂ)

def KOrder (X : Measure Config) (r : ℕ) :=
  ∀ F : Test r, KTest F →
    (∀ᵐ C ∂X, Summable fun l : Fin r ↪ C.Label => F (fun i => (l i).1)) ∧
    Integrable (fun C => C.factorialSum F) X ∧ Agrees X F

def KLaw (X : Measure Config) := IsProbabilityMeasure X ∧ ∀ r, 0 < r → KOrder X r

theorem total_smooth (r : ℕ) : ContDiff ℝ ∞ (@total r) := by
  unfold total
  fun_prop

theorem trace_near (hk : KTest F) (hc : HasCompactSupport (fourier F)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ tsupport (fourier F), |total ξ| ≤ δ → ∀ i, |ξ i| < 1 := by
  let U := {ξ : Coordinates r | ∀ i, |ξ i| < 1}
  have hu : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  let s := tsupport (fourier F) ∩ Uᶜ
  have hs : IsCompact s := IsCompact.inter_right hc hu.isClosed_compl
  rcases s.eq_empty_or_nonempty with he|hn
  · refine ⟨1,zero_lt_one,fun ξ hξ _ => ?_⟩
    change ξ ∈ U
    exact by_contradiction fun h => Set.notMem_empty ξ (he ▸ (show ξ ∈ s from ⟨hξ,h⟩))
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hn (total_smooth r).continuous.abs.continuousOn
  have hp : 0 < |total x| := by
    apply abs_pos.mpr
    intro h
    exact hx.2 (old_trace_to_box x h ((hk x hx.1).resolve_left (not_not.mpr h)))
  refine ⟨_,half_pos hp,fun ξ hξ ht => ?_⟩
  change ξ ∈ U
  exact by_contradiction fun h => (half_lt_self hp).not_ge
    ((hm (show ξ ∈ s from ⟨hξ,h⟩)).trans ht)

theorem fourier_sub (F G : Test r) : fourier (F-G) = fourier F - fourier G := by
  rw [←spectrum_eq,←spectrum_eq,←spectrum_eq,map_sub]
  rfl

theorem trace_split (hk : KTest F) (hc : HasCompactSupport (fourier F)) :
    ∃ G : Test r, Box 1 G ∧ HasCompactSupport (fourier (F-G)) ∧
      ∀ ξ ∈ tsupport (fourier (F-G)), total ξ ≠ 0 := by
  obtain ⟨δ,hδ,hu⟩ := trace_near hk hc
  let b : ContDiffBump (0 : ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let u (ξ : Coordinates r) := (b (total ξ):ℂ)
  have hd : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (total_smooth r))
  let v := fourier F
  have hv : ContDiff ℝ ∞ v := by rw [show v = ⇑(spectrum r F) from (spectrum_eq F).symm]; exact (spectrum r F).smooth ⊤
  let g := Work2.schwartzOfCompactSmooth (v * u) (hv.mul hd)
    (show HasCompactSupport v from hc).mul_right
  let G := synth r g
  have hg : fourier G = v * u := fourier_synth g
  have hr : fourier (F - G) = v - v * u := by
    rw [fourier_sub,hg]
  have hsub : tsupport (fourier (F - G)) ⊆ tsupport v := by
    rw [hr]
    apply closure_minimal _ (isClosed_tsupport _)
    intro ξ hξ
    exact subset_tsupport _ (show ξ ∈ Function.support v from fun h =>
      hξ (by simp only [Pi.sub_apply,Pi.mul_apply,h,zero_mul,sub_zero]))
  refine ⟨G,?_,IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hsub,?_⟩
  · rw [Box,hg]
    refine ⟨IsCompact.of_isClosed_subset hc (isClosed_tsupport _) tsupport_mul_subset_left,
      fun ξ hξ => hu _ (tsupport_mul_subset_left hξ) ?_⟩
    have h : ξ ∈ tsupport u := tsupport_mul_subset_right hξ
    have hs : tsupport u ⊆ {x | |total x| ≤ δ} := by
      apply closure_minimal _ (isClosed_le (total_smooth r).continuous.abs continuous_const)
      intro x hx
      exact le_of_not_gt fun h' => hx (by
        unfold u
        rw [b.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact h'.le),Complex.ofReal_zero])
    exact hs h
  · intro ξ hξ he
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hξ
    rw [hr]
    have hb : ∀ᶠ x in 𝓝 ξ, b (total x) = 1 :=
      ((total_smooth r).continuous.tendsto ξ).eventually (by rw [he];exact b.eventuallyEq_one)
    filter_upwards [hb] with x hx
    simp only [Pi.sub_apply,Pi.mul_apply,u,hx,Complex.ofReal_one,mul_one,sub_self,Pi.zero_apply]

end Mimics.HalfTest
