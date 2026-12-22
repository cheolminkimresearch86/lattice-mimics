module

public import Mimics.NearNoise
public import Mimics.CenterIntegral
public import Mimics.ExteriorPositive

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

def loss (K : ℕ) (c C : ℝ) := 2312*errorConst K C + 13*c/16

theorem loss_pos (K : ℕ) (hc : 0 < c) (hC : 0 < C) : 0 < loss K c C := by
  have hh := error_const_pos K hC
  unfold loss; positivity

theorem interior_potential (h : Cuts.Large N n H) (hk : 2 ≤ K) (hn : K < N)
    (hs : (K:ℝ) ≤ √(N:ℝ)) (hc : 0 < c) (hC : 0 < C) (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hel : Eligible N n H ρ c C S)
    (hd : 1 ≤ radius n K - |x|) :
    let R := radius n K
    let d := R-|x|
    √d * (c/16*Cuts.ell N d + c/16*H - loss K c C * (1+tailScale N d)) ≤
      potential R (field N n K ρ S) x := by
  obtain ⟨b,e,hh,_,hi,_⟩ := field_components h hk hC hρ hm hel
  have hx : |x| < radius n K := by linarith
  have h1 := interior_drift hh hn hs hc hx hd
  have h2 := (abs_le.mp (interior_error hh hn hx hd)).1
  have h3 := error_const_pos K hC
  have h4 := scale_one N (radius n K - |x|)
  have h5 : 0 ≤ √(radius n K - |x|) *
      (2312*errorConst K C + 13*c/16 * tailScale N (radius n K - |x|)) := by positivity
  dsimp only
  rw [hi x hx]
  unfold loss
  linarith only [h1,h2,h5]

theorem choose_height (hc : 0 < c) (hC : 0 < C) (K : ℕ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ N : ℕ, ∀ d : ℝ,
      c/32*Cuts.ell N d + 1 ≤ c/16*Cuts.ell N d + c/16*H -
        loss K c C * (1+tailScale N d) := by
  obtain ⟨T,_,ht⟩ := absorb_scale (loss_pos K hc hC).le (show 0 < c/32 by positivity)
  refine ⟨max 1 ((1+loss K c C + T)/(c/16)),le_max_left _ _,?_⟩
  intro H hH N d
  have hu := (div_le_iff₀ (by positivity : 0 < c/16)).mp ((le_max_right _ _).trans hH)
  unfold tailScale
  linarith only [hu,ht _ (Cuts.ell_one N d)]

theorem gain_ready (K : ℕ) (H : ℝ) (hρ : ρ ∈ Set.Ico (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, K < N ∧ (K:ℝ) ≤ √(N:ℝ) ∧ H ≤ √(N:ℝ) ∧
      density N ρ ∈ Set.Icc (0:ℝ) 1 := by
  have hs : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop K,hs.eventually (eventually_ge_atTop (K:ℝ)),
    hs.eventually (eventually_ge_atTop H),density_eventually hρ.2] with N hn hk hh hm
  have hh' : 0 ≤ 1/(N:ℝ) := by positivity
  exact ⟨hn,hk,hh,by linarith [hρ.2],by unfold density;linarith [hρ.1]⟩

end Mimics.Endpoint
