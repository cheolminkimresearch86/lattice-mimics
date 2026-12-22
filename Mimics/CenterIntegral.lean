module

public import Mimics.CenterKernel
public import Mimics.GainIntegral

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

theorem center_drift (h : ComponentData N n K H c C b e v) :
    c*H*√(N:ℝ) ≤ ∫ u in gridline K (n-n/2)..gridline K (n-n/2+(2*(n/2)+1)),
      inward n K false b u := by
  have hc := h.pos
  have hh : n-n/2+(2*(n/2)+1) ≤ Cuts.len n := by unfold Cuts.len;omega
  rw [inward_mass (by positivity) (drift_cap h) hh]
  apply h.central.trans_eq
  unfold Cuts.mass
  apply sum_congr rfl
  intro i hi
  rw [Cuts.face,ite_eq_left ((Finset.mem_Ico.mp hi).2.trans_le hh)]
  rfl

theorem central_integral (h : ComponentData N n K H c C b e v) (hk : K < N)
    (hx : |x| < radius n K) :
    c*H*√(radius n K-|x|)/8 ≤
      ∫ y, drift n K b y * gain (radius n K) x y ∂innerVol (radius n K) := by
  let R := radius n K
  let p := gridline K (n-n/2)
  let q := gridline K (n-n/2+(2*(n/2)+1))
  let g := fun u => inward n K false b u * gain R x (u-R)
  have hr : 0 < R := positive_radius n K
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < R-|x| := sub_pos.mpr hx
  have hi : IntervalIntegrable g volume 0 (2*R) :=
    toward_int hr (interior_gain (components_bdd h).1 hx).1 false
  have hg : ∀ u, 0 ≤ g u :=
    fun u => mul_nonneg (inward_nonneg h false u) (gain_nonneg hr.le _ _)
  obtain ⟨hp,hpq,hq,hu⟩ := center_segment h.guards n
  rw [←toward_all hr false]
  change _ ≤ ∫ u in (0:ℝ)..2*R, g u
  apply le_trans _ (intervalIntegral.integral_mono_interval hp hpq hq
    (ae_of_all _ hg) hi)
  let a := √(R-|x|)/(8*√(N:ℝ))
  have ha : 0 ≤ a := by unfold a;positivity
  apply le_trans _ (intervalIntegral.integral_mono_ae_restrict hpq
    ((inward_int h false p q).const_mul a) (ordered_interval hi hp hpq hq) ?_)
  · rw [intervalIntegral.integral_const_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (center_drift h) ha)
    exact le_of_eq (by unfold a R;field_simp)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=p) (b:=q)),
    (volume.restrict (Set.Icc p q)).ae_ne (x+R)] with u huu hn
  have hh : x ≠ u-R := by intro he;apply hn;linarith
  dsimp only [g]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (center_kernel hx (hu u huu) hh (radius_le h.large.upper hk))
    (inward_nonneg h false u)

theorem interior_drift (h : ComponentData N n K H c C b e v)
    (hk : K < N) (hs : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c)
    (hx : |x| < radius n K) (hd : 1 ≤ radius n K - |x|) :
    √(radius n K-|x|) * (c/16 * Cuts.ell N (radius n K-|x|) + c/16*H - 13*c/16) ≤
      ∫ y, drift n K b y * gain (radius n K) x y ∂innerVol (radius n K) := by
  linarith only [central_integral h hk hx,interior_rings h (by omega) hs hc hx hd]

end Mimics.Endpoint
