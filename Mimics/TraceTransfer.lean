module

public import Mimics.TraceDifference
public import Mimics.Continuity

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open SchwartzMap
open scoped ContDiff
variable {r : ℕ} {b : ℝ} {X : Measure Config} {F : Test r}

def mean (X : Measure Config) (F : Test r) := ∫ C, C.factorialSum F ∂X
def ref (F : Test r) := ∫ x, F x * (sineDensity x:ℂ)

theorem ref_sub (F G : Test r) : ref (F-G) = ref F - ref G := by
  unfold ref
  rw [←integral_sub (reference_integrable F) (reference_integrable G)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => sub_mul _ _ _

theorem mean_sub [IsProbabilityMeasure X] (hb : 0 < b) (hr : 0 < r)
    (h : AtOrder b X r) (F G : Test r) : mean X (F-G) = mean X F - mean X G := by
  unfold mean
  rw [←integral_sub (factorial_integrable hb hr h F) (factorial_integrable hb hr h G)]
  apply integral_congr_ae
  filter_upwards [ae_all_orders hb hr h] with C hc
  exact (hc r F).tsum_sub (hc r G)

theorem mean_translation (hi : Invariant X) (F : Test r) (t : ℝ) :
    mean X (translated F (fun _ => t)) = mean X F := by
  have he : X.map (move t) = X := (hi t).trans Measure.map_id
  unfold mean
  conv_rhs => rw [←he,integral_map_equiv]
  simp_rw [translate_factorial]

theorem compact_transfer (hr : 0 < r) (hm : Mimic 1 X) (hi : Invariant X)
    (hk : KTest F) (hc : HasCompactSupport (fourier F)) : Agrees X F := by
  let _ := hm.1
  have h := hm.2 r hr
  have hs := mean_sub zero_lt_one hr h
  obtain ⟨G,hg,hc',hz⟩ := trace_split hk hc
  obtain ⟨t,H,hd⟩ := difference hc' hz
  have hx : mean X (F-G) = ref (F-G) := by
    rw [hd,hs,ref_sub,mean_translation hi,sub_self]
    exact (sub_eq_zero.mpr (reference_translate H t)).symm
  rw [hs,ref_sub,show mean X G = ref G from (h G hg).2.2] at hx
  exact sub_left_injective hx

theorem compact_approx (F : Test r) :
    ∃ G : ℝ → Test r, Tendsto G (𝓝[≠] 0) (𝓝 F) ∧
      ∀ ε, ε ≠ 0 → HasCompactSupport (fourier (G ε)) ∧
        tsupport (fourier (G ε)) ⊆ tsupport (fourier F) := by
  let b : ContDiffBump (0 : Coordinates r) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let H (ε : ℝ) := smulLeftCLM ℂ (fun x => b (ε • x)) (spectrum r F)
  have ht : Tendsto H (𝓝 0) (𝓝 (spectrum r F)) :=
    tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport b.eventuallyEq_one _
  refine ⟨fun ε => synth r (H ε),?_,fun ε he => ?_⟩
  · have hh := (synth r).continuous.continuousAt.tendsto.comp ht
    rw [invert] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  · have hu : HasCompactSupport (fun x => b (ε • x)) := b.hasCompactSupport.comp_smul he
    rw [fourier_synth,←spectrum_eq F]
    unfold H
    rw [smulLeftCLM_apply (hu.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul _)))]
    exact ⟨hu.smul_right,tsupport_smul_subset_right _ _⟩

theorem transfer_K (hm : Mimic 1 X) (hi : Invariant X) : KLaw X := by
  let _ := hm.1
  refine ⟨hm.1,fun r hr F hk => ?_⟩
  have h := hm.2 r hr
  refine ⟨(ae_all_orders zero_lt_one hr h).mono (fun _ hc => hc r F),
    factorial_integrable zero_lt_one hr h F,?_⟩
  obtain ⟨G,ht,hg⟩ := compact_approx F
  refine tendsto_nhds_unique ((factorial_continuous zero_lt_one hr h).continuousAt.tendsto.comp ht)
    (((reference_continuous hr).continuousAt.tendsto.comp ht).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨hc,hs⟩ := hg ε he
  exact Eq.symm (compact_transfer hr hm hi (fun _ hξ => hk _ (hs hξ)) hc)

end Mimics.HalfTest
