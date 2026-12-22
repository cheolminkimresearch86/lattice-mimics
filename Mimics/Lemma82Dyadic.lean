module

public import Mimics.DyadicGain
public import Mimics.Lemma82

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

theorem lemma_8_2_dyadic (hρ : ρ ∈ Set.Ico (0:ℝ) 1) (hc : 0 < c) (hC : 0 < C)
    (hk : 2 ≤ K) :
    (∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc N (2*N), ∀ S,
      DyadicEligible N n H ρ c C S → ExteriorPos N n K ρ S ∧ LowerGain N n K H ρ c C S) ∧
    (∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ᶠ N : ℕ in atTop,
      ∀ n ∈ Finset.Icc N (2*N), ∀ S, DyadicEligible N n H ρ c C S →
        ExteriorPos N n K ρ S ∧ SiteGain N n K ρ c S) := by
  have h1 : ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc N (2*N), ∀ S,
      DyadicEligible N n H ρ c C S → ExteriorPos N n K ρ S ∧ LowerGain N n K H ρ c C S := by
    intro H hH
    filter_upwards [gain_ready K H hρ,exterior_positive_dyadic hk hρ hc hC] with N hr hp
    intro n hn S he
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hnK,hk',hh,hm⟩ := hr
    have h : Cuts.Large N n H := ⟨hl,hu,hH,hh⟩
    exact ⟨hp n H S h he,fun _ => interior_potential_dyadic h hk hnK hk' hc hC ⟨hρ.1,hρ.2.le⟩ hm he⟩
  obtain ⟨T,ht,hh⟩ := choose_height hc hC K
  refine ⟨h1,T,ht,fun H hH => ?_⟩
  filter_upwards [h1 H (ht.trans hH),least_scale hc K] with N hg hl
  intro n hn S he
  obtain ⟨hp,hu⟩ := hg n hn S he
  refine ⟨hp,fun i hi => ?_⟩
  obtain ⟨hd,hk'⟩ := selected_depth hk (he.1 hi)
  exact (hl _ hd hk').trans ((mul_le_mul_of_nonneg_left (hh H hH N _) (sqrt_nonneg _)).trans
    (hu _ hd))

theorem prescribed_gain_dyadic (hρ : ρ ∈ Set.Ico (0:ℝ) 1) (hc : 0 < c) (hC : 0 < C)
    (A : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n ∈ Finset.Icc N (2*N), ∀ S, DyadicEligible N n H ρ c C S →
        ExteriorPos N n K ρ S ∧
        ∀ i ∈ S, A*log N ≤ potential (radius n K) (field N n K ρ S) i := by
  have hs : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,h2,hk⟩ := ((eventually_ge_atTop 2).and
    (hs.eventually (eventually_ge_atTop (A/(c/64))))).exists
  obtain ⟨H,hH,hu⟩ := (lemma_8_2_dyadic hρ hc hC h2).2
  refine ⟨K,h2,H,hH,?_⟩
  filter_upwards [hu H le_rfl,eventually_ge_atTop 1] with N he hn
  intro n ht S hh
  obtain ⟨hp,hg⟩ := he n ht S hh
  have hl := (div_le_iff₀ (by positivity : 0 < c/64)).mp hk
  rw [mul_comm] at hl
  exact ⟨hp,fun i hi => (mul_le_mul_of_nonneg_right hl
    (log_nonneg (by exact_mod_cast hn))).trans (hg i hi)⟩

end Mimics.Endpoint
