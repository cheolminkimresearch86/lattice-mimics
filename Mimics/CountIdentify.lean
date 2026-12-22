module

public import Mimics.CountSeries
public import Mimics.CriticalFixed

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a B : ℝ} {μ : ℕ → Law} {ν : Law} {A D : ℕ → ℝ} {P : Measure Counts}

theorem box_eventually {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F)
    (h : Tendsto D atTop (𝓝 B)) : ∀ᶠ n in atTop, Box (D n) F := by
  have hu : ∀ᶠ n in atTop, ∀ i, ∀ ξ ∈ tsupport (fourier F), |ξ i| < D n := by
    refine eventually_all.mpr fun i => ?_
    by_cases hn : (tsupport (fourier F)).Nonempty
    · obtain ⟨ξ,hξ,hm⟩ := hf.1.exists_isMaxOn hn (continuous_apply i).abs.continuousOn
      filter_upwards [h.eventually (lt_mem_nhds (hf.2 ξ hξ i))] with n hn'
      exact fun η hη => lt_of_le_of_lt (hm hη) hn'
    · exact Eventually.of_forall fun _ ξ hξ => (hn ⟨ξ,hξ⟩).elim
  exact hu.mono fun _ hn => ⟨hf.1,fun ξ hξ i => hn i ξ hξ⟩

theorem varying_grid (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ)
    {d : ℝ} (hd : a/2 ≤ d) (u : Sites r) :
    ‖F (loc d 0 u)‖ ≤ decayCost (dilated F a ha) * (2^(2*r) * radial (vec u)) := by
  have hh : 1/2 ≤ d/a := (le_div_iff₀ ha).mpr (by linarith)
  have hx : loc d 0 u = a • ((d/a) • vec u) := by
    rw [smul_smul,mul_div_cancel₀ _ ha.ne',loc_eq]
    simp only [show (fun _ : Fin r => (0:ℝ)) = 0 from rfl,zero_add]
  rw [hx,← dilated_apply F a ha]
  exact (radial_bound _ _).trans
    (mul_le_mul_of_nonneg_left (radial_smul _ hh) (decayCost_nn _))

theorem varying_series (ha : 0 < a) (hr : 0 < r) (F : SchwartzMap (Coordinates r) ℂ)
    (ht : Tendsto μ atTop (𝓝 ν)) (hb : Bounds μ) (hs : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun n => series (A n) (μ n) F) atTop (𝓝 (series a ν F)) := by
  obtain ⟨C,hc,hu⟩ := hb r hr
  unfold series
  refine tendsto_tsum_of_dominated_convergence
    ((((summable_radial r).mul_left (2^(2*r))).mul_left (decayCost (dilated F a ha))).mul_left
      ((r:ℝ)*C)) (fun u => ?_) ?_
  · have hg : Continuous fun d => F (loc d 0 u) := by
      simp only [loc_eq]
      exact F.continuous.comp (continuous_id.smul continuous_const)
    exact ((Complex.continuous_ofReal.tendsto _).comp (coeff_limit hr ht hb u)).mul
      ((hg.tendsto _).comp hs)
  · filter_upwards [hu,hs.eventually (le_mem_nhds (half_lt_self ha))] with n hn hh u
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (coeff_bound hr hn u).2 (varying_grid ha F hh u) (norm_nonneg _) (by positivity)

theorem limit_mimic (ha : 0 < a) (hB : 0 < B) (h : TestSequence a B A D μ)
    (ht : Tendsto μ atTop (𝓝 ν)) : Mimic B (fixed ha 0 ν) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (embedding_grid ha 0).measurable.aemeasurable).mpr
    inferInstance, fun r hr F hf => ?_⟩
  have hb := sequence_bounds hB h
  obtain ⟨C,hc,hu⟩ := hb r hr
  obtain ⟨hs,hi,he⟩ := series_eq ha F hr (limit_moment ht hc hu)
  refine ⟨hs,hi,he.trans ?_⟩
  refine tendsto_nhds_unique (varying_series ha hr F ht hb h.spacing) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [hu,h.match_order r hr,box_eventually hf h.band] with n hn hm hh
  exact (hm F hh).2.2.symm.trans (series_eq (h.pos n) F hr hn).2.2

theorem identify (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (he : threshold P ≤ a*B) (h : TestSequence a B A D μ)
    (ht : Tendsto μ atTop (𝓝 ν)) : (ν : Measure Counts) = P :=
  Endpoint.fixed_threshold ha hB hw hp he _ ⟨inferInstance,limit_mimic ha hB h ht⟩

end Mimics.Stability
