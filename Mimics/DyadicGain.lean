module

public import Mimics.DyadicDrift
public import Mimics.InteriorPotential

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

theorem center_drift_dyadic (h : DyadicData N n K H c C b e v) :
    c*H*√(N:ℝ) ≤ ∫ u in gridline K (n-n/2)..gridline K (n-n/2+(2*(n/2)+1)),
      inward n K false b u := by
  have hc := h.core.pos
  have hh : n-n/2+(2*(n/2)+1) ≤ Cuts.len n := by unfold Cuts.len;omega
  rw [inward_mass (by positivity) (drift_cap h.core) hh]
  apply h.central.trans_eq
  unfold Cuts.mass
  apply sum_congr rfl
  intro i hi
  rw [Cuts.face,ite_eq_left ((Finset.mem_Ico.mp hi).2.trans_le hh)]
  rfl

theorem central_integral_dyadic (h : DyadicData N n K H c C b e v) (hk : K < N)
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
    toward_int hr (interior_gain (components_bdd h.core).1 hx).1 false
  have hg : ∀ u, 0 ≤ g u :=
    fun u => mul_nonneg (inward_nonneg h.core false u) (gain_nonneg hr.le _ _)
  obtain ⟨hp,hpq,hq,hu⟩ := center_segment h.core.guards n
  rw [←toward_all hr false]
  change _ ≤ ∫ u in (0:ℝ)..2*R, g u
  apply le_trans _ (intervalIntegral.integral_mono_interval hp hpq hq
    (ae_of_all _ hg) hi)
  let a := √(R-|x|)/(8*√(N:ℝ))
  have ha : 0 ≤ a := by unfold a;positivity
  apply le_trans _ (intervalIntegral.integral_mono_ae_restrict hpq
    ((inward_int h.core false p q).const_mul a) (ordered_interval hi hp hpq hq) ?_)
  · rw [intervalIntegral.integral_const_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (center_drift_dyadic h) ha)
    exact le_of_eq (by unfold a R;field_simp)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=p) (b:=q)),
    (volume.restrict (Set.Icc p q)).ae_ne (x+R)] with u huu hn
  have hh : x ≠ u-R := by intro he;apply hn;linarith
  dsimp only [g]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (center_kernel hx (hu u huu) hh (radius_le h.core.large.upper hk))
    (inward_nonneg h.core false u)

theorem interior_drift_dyadic (h : DyadicData N n K H c C b e v)
    (hk : K < N) (hs : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c)
    (hx : |x| < radius n K) (hd : 1 ≤ radius n K - |x|) :
    √(radius n K-|x|) * (c/16 * Cuts.ell N (radius n K-|x|) + c/16*H - 13*c/16) ≤
      ∫ y, drift n K b y * gain (radius n K) x y ∂innerVol (radius n K) := by
  linarith only [central_integral_dyadic h hk hx,interior_rings_dyadic h (by omega) hs hc hx hd]

theorem interior_potential_dyadic (h : Cuts.Large N n H) (hk : 2 ≤ K) (hn : K < N)
    (hs : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c) (hC : 0 < C) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hel : DyadicEligible N n H ρ c C S)
    (hd : 1 ≤ radius n K - |x|) :
    let R := radius n K
    let d := R-|x|
    √d * (c/16*Cuts.ell N d + c/16*H - loss K c C * (1+tailScale N d)) ≤
      potential R (field N n K ρ S) x := by
  obtain ⟨b,e,hh,_,hi,_⟩ := dyadic_components h hk hC hρ hm hel
  have hx : |x| < radius n K := by linarith
  have h1 := interior_drift_dyadic hh hn hs hc hx hd
  have h2 := (abs_le.mp (interior_error hh.core hn hx hd)).1
  have h3 := error_const_pos K hC
  have h4 := scale_one N (radius n K - |x|)
  have h5 : 0 ≤ √(radius n K - |x|) *
      (2312*errorConst K C + 13*c/16 * tailScale N (radius n K - |x|)) := by positivity
  dsimp only
  rw [hi x hx]
  unfold loss
  linarith only [h1,h2,h5]

theorem exterior_positive_dyadic (hk : 2 ≤ K) (hρ : ρ ∈ Set.Ico (0:ℝ) 1) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ n H S, Cuts.Large N n H → DyadicEligible N n H ρ c C S →
    ∀ z, radius n K < |z| →
      0 < density N ρ + correction (radius n K) (field N n K ρ S) z := by
  have hs : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small_tail (4*errorConst K C) hc hρ.2, density_eventually hρ.2,
    hs.eventually (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with N ht hm hu hN
  have hm0 : 0 < density N ρ := by linarith [hρ.2]
  have hm1 : density N ρ ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨hm0.le,?_⟩
    unfold density;linarith [hρ.1,show 0 ≤ 1/(N:ℝ) by positivity]
  intro n H S h hS z hz
  obtain ⟨b,e,hcpt,_,_,he⟩ := dyadic_components h hk hC ⟨hρ.1,hρ.2.le⟩ hm1 hS
  rw [he z hz]
  obtain ⟨side,t,hp,rfl⟩ := outside_tip (positive_radius n K) hz
  have h1 := (abs_le.mp (exterior_noise hcpt.core side hp)).1
  have h2 := scaled_drift hcpt.core side hp
  have hpi : 0 < π*√t := by positivity
  apply pos_of_mul_pos_right (a:=π*√t) _ hpi.le
  by_cases h3 : t ≤ √(N:ℝ)
  · have h4 := exterior_drift_dyadic hcpt side hN hu hc hp h3
    linarith only [ht.1,h1,h4,mul_pos hpi hm0]
  · have h4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (not_le.mp h3).le) pi_pos.le) hm0.le
    linarith only [ht.2,h1,h2,h4]

end Mimics.Endpoint
