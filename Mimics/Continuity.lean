module

public import Mimics.Decay

@[expose] public section
/-! First dominate the tuple series, then integrate over configurations.
The exceptional set for the polynomial envelope is independent of n. -/
noncomputable section
open Work2.Model MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Mimics
variable {X : Measure Config} {B : ℝ} {r : ℕ}
  {G : ℕ → SchwartzMap (Coordinates r) ℂ} {F : SchwartzMap (Coordinates r) ℂ}

theorem reference_limit (hr : 0 < r) (hc : Controlled G F) :
    Tendsto (fun n => ∫ x, G n x * (sineDensity x : ℂ)) atTop
      (𝓝 (∫ x, F x * (sineDensity x : ℂ))) := by
  obtain ⟨ht,k,_,hk⟩ := hc
  exact tendsto_integral_of_dominated_convergence (fun x => k * radial x)
    (fun n => (reference_integrable (G n)).aestronglyMeasurable)
    ((radial_integrable hr).const_mul k)
    (fun n => ae_of_all _ (fun x => (reference_norm (G n) x).trans (hk n x)))
    (ae_of_all _ (fun x => (ht x).mul tendsto_const_nhds))

theorem reference_continuous (hr : 0 < r) :
    Continuous (fun F : SchwartzMap (Coordinates r) ℂ => ∫ x, F x * (sineDensity x : ℂ)) :=
  continuous_iff_seqContinuous.mpr fun _ _ h => reference_limit hr (controlled_of_tendsto h)

variable [IsProbabilityMeasure X]

theorem radial_majorant (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ U : Coordinates r → ℂ, (∀ x, ‖U x‖ = k * radial x) ∧
      Integrable (fun C => (absoluteMass C U).toReal) X ∧
      ∀ᵐ C ∂X, Summable (fun l : Fin r ↪ C.Label => ‖U (fun i => (l i).1)‖) := by
  let U (x : Coordinates r) : ℂ := ↑(k * radial x)
  have eq (x : Coordinates r) : ‖U x‖ = k * radial x :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (mul_nonneg hk (radial_nn x)))
  have mU : Measurable U := by unfold U radial; fun_prop
  have m : Measurable (fun C => absoluteMass C U) :=
    Config.measurable_injective_sum id measurable_id mU.eNorm
  have hf : (∫⁻ C, absoluteMass C U ∂X) < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono (absoluteMass_bound (F:=U) hk (fun x =>
      (eq x).le.trans (mul_le_mul_of_nonneg_left (radial_product x) hk))))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Tail.weightSum_moment hB hr h)
  refine ⟨U,eq,integrable_toReal_of_lintegral_ne_top m.aemeasurable hf.ne,?_⟩
  filter_upwards [ae_lt_top m hf.ne] with C hC
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hC.ne

theorem factorial_limit (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    (hc : Controlled G F) :
    Tendsto (fun n => ∫ C, C.factorialSum (G n) ∂X) atTop
      (𝓝 (∫ C, C.factorialSum F ∂X)) := by
  obtain ⟨ht,k,hk,hg⟩ := hc
  obtain ⟨U,he,hi,hs⟩ := radial_majorant hB hr h hk
  have hd (n : ℕ) (C : Config) (l : Fin r ↪ C.Label) :
      ‖G n (fun i => (l i).1)‖ ≤ ‖U (fun i => (l i).1)‖ := by rw [he]; apply hg
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (factorial_integrable hB hr h (G n)).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [hs, ae_all_orders hB hr h] with C hC hS
    have hv := (hS r (G n)).norm
    have hu : Summable (fun l : Fin r ↪ C.Label => U (fun i => (l i).1)) :=
      summable_norm_iff.mp hC
    have hp : 0 ≤ absoluteSum C U := tsum_nonneg fun _ => norm_nonneg _
    rw [absoluteMass_eq hu, ENNReal.toReal_ofReal hp]
    exact (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum (hd n C) hC)
  · filter_upwards [hs] with C hC
    exact tendsto_tsum_of_dominated_convergence
      (f := fun n (l : Fin r ↪ C.Label) => G n (fun i => (l i).1))
      (g := fun l => F (fun i => (l i).1)) hC
      (fun l => ht (fun i => (l i).1)) (Eventually.of_forall fun n => hd n C)

theorem factorial_continuous (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r) :
    Continuous (fun F : SchwartzMap (Coordinates r) ℂ => ∫ C, C.factorialSum F ∂X) :=
  continuous_iff_seqContinuous.mpr fun _ _ ht => factorial_limit hB hr h (controlled_of_tendsto ht)

end Mimics
