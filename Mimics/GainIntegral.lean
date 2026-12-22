module

public import Mimics.TipGain

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

def gainFn (R d : ℝ) (f : ℝ → ℝ) (u : ℝ) := f u * inwardGain R d u

theorem toward_int (hr : 0 < R) (hi : Integrable f (innerVol R)) (side : Bool) :
    IntervalIntegrable (toward R side f) volume 0 (2*R) := by
  have hh : IntervalIntegrable f volume (-R) R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hi)
  cases side
  · simpa only [neg_add_cancel,←two_mul] using! hh.comp_sub_right R
  · simpa only [sub_self,sub_neg_eq_add,←two_mul] using! (hh.comp_sub_left R).symm

theorem gain_push (hx : |x| < R) (he : x = tip R side d) (hb : BddData R A f) :
    IntervalIntegrable (gainFn R d (toward R side f)) volume 0 (2*R) ∧
    (∫ y, f y * gain R x y ∂innerVol R) =
      ∫ u in (0:ℝ)..2*R, gainFn R d (toward R side f) u := by
  have hr := (abs_nonneg x).trans_lt hx
  have hi := (interior_gain hb hx).1
  have hh : gainFn R d (toward R side f) = toward R side (fun y => f y * gain R x y) := by
    funext u
    rw [gainFn,toward,toward,he,gain_tip]
  rw [hh]
  exact ⟨toward_int hr hi side,(toward_all hr side _).symm⟩

theorem interior_rings (h : ComponentData N n K H c C b e v)
    (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c)
    (hx : |x| < radius n K) (hd : 1 ≤ radius n K - |x|) :
    (Cuts.ell N (radius n K - |x|)-13)/2 * (√(radius n K - |x|)/4*c) ≤
      ∫ y, drift n K b y * gain (radius n K) x y ∂innerVol (radius n K) := by
  obtain ⟨side,he⟩ := interior_tip hx
  obtain ⟨hi,hp⟩ := gain_push hx he (components_bdd h).1
  rw [hp]
  apply drift_rings h hN hk hd side hc (by positivity) hi
  · intro u _
    exact mul_nonneg (inward_nonneg h side u) (gain_nonneg (positive_radius n K).le _ _)
  intro j hj u hu
  obtain ⟨_,_,h1,h2,h3,_⟩ := ring_bounds h.large.lower hk hd hj
  rw [gainFn,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ring_kernel (zero_lt_one.trans_le hd) (sub_le_self _ (abs_nonneg x))
      (h3.trans hu.1) (hu.2.trans h1) (hu.2.trans h2)) (inward_nonneg h side _)

end Mimics.Endpoint
