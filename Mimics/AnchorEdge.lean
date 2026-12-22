module

public import Mimics.AnchorSpectrum

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling Work2
variable {r : ℕ} {s : Set (Coordinates r)}

theorem carrier_sine (l : Sites r → ℝ) (hs : ∀ t : ℝ, |t| ≤ 1/2 →
    ∃ ξ ∈ s, ∃ c : ℂ, ∀ z, modulation t (l z) = c * osc (vec z) ξ) :
    carried s (fun z => sineKernel (l z)) := by
  intro H h
  constructor
  · refine Summable.of_norm_bounded h.norm fun z => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sineKernel_le_one _)
  intro hz
  let G (z : Sites r) (t : ℝ) := H z * modulation t (l z)
  have hi (z) : Integrable (G z) bandMeasure := by
    refine (integrable_const ‖H z‖).mono' (by unfold G modulation;fun_prop) ?_
    exact ae_of_all _ fun t => by simp [G,norm_modulation]
  have hsum : Summable (fun z => ∫ t, ‖G z t‖ ∂bandMeasure) := by
    simp only [G,norm_mul,norm_modulation,mul_one,integral_const,smul_eq_mul]
    exact h.norm.mul_left _
  have he (z) : H z * (sineKernel (l z):ℂ) = ∫ t, G z t ∂bandMeasure := by
    rw [←box_modulation,←integral_const_mul]
  simp_rw [he]
  rw [(hasSum_integral_of_summable_integral_norm hi hsum).tsum_eq]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨ξ,hξ,c,hc⟩ := hs t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  change (∑' z, H z * modulation t (l z)) = 0
  simp_rw [hc,mul_left_comm (H _) c]
  rw [tsum_mul_left,hz ξ hξ,mul_zero]

abbrev Node (r : ℕ) (T : Finset ℤ) := Fin r ⊕ ↥T
variable {T : Finset ℤ}
def atNode (z : Sites r) : Node r T → ℤ := Sum.elim z Subtype.val
def origin : Node r T → ℝ := Sum.elim (fun _ => 0) (fun j => (j.val:ℝ))
def impulse (d : ℝ) : Node r T → Coordinates r := Sum.elim
  (fun i k => if k = i then d else 0) (fun _ => 0)

theorem impulse_apply (p : Node r T) (d : ℝ) (z : Sites r) :
    ∑ i, vec z i * impulse d p i = d * ((atNode z p:ℝ) - origin p) := by
  cases p <;> simp [atNode,origin,impulse,vec,mul_ite,mul_comm]

theorem carrier_edge (p q : Node r T) (d : ℝ)
    (hs : ∀ t : ℝ, |t| ≤ 1/2 → impulse (t*d) q - impulse (t*d) p ∈ s) :
    carried s (fun z => sineKernel (d * ((atNode z p:ℝ) - atNode z q))) := by
  apply carrier_sine
  intro t ht
  refine ⟨_,hs t ht,modulation t (d * (origin p - origin q)),fun z => ?_⟩
  rw [osc,modulation,modulation,←Complex.exp_add]
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,impulse_apply]
  congr 1
  push_cast
  ring

end Mimics.Coupling
