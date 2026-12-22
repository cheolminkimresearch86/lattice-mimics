module

public import Mimics.ExteriorDrift
public import Mimics.ScaleAbsorb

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

theorem outside_tip (_hr : 0 < R) (hz : R < |z|) :
    ∃ side : Bool, ∃ t : ℝ, 0 < t ∧ z = tip R side (-t) := by
  rcases lt_abs.mp hz with h|h
  · exact ⟨true,z-R,by linarith,by simp [tip]⟩
  · exact ⟨false,-z-R,by linarith,by simp [tip]⟩

theorem exterior_positive (hk : 2 ≤ K) (hρ : ρ ∈ Set.Ico (0:ℝ) 1) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ n H S, Cuts.Large N n H → Eligible N n H ρ c C S →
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
  obtain ⟨b,e,hcpt,_,_,he⟩ := field_components h hk hC ⟨hρ.1,hρ.2.le⟩ hm1 hS
  rw [he z hz]
  obtain ⟨side,t,hp,rfl⟩ := outside_tip (positive_radius n K) hz
  have h1 := (abs_le.mp (exterior_noise hcpt side hp)).1
  have h2 := scaled_drift hcpt side hp
  have hpi : 0 < π*√t := by positivity
  apply pos_of_mul_pos_right (a:=π*√t) _ hpi.le
  by_cases h3 : t ≤ √(N:ℝ)
  · have h4 := exterior_drift hcpt side hN hu hc hp h3
    linarith only [ht.1,h1,h4,mul_pos hpi hm0]
  · have h4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (not_le.mp h3).le) pi_pos.le) hm0.le
    linarith only [ht.2,h1,h2,h4]

end Mimics.Endpoint
