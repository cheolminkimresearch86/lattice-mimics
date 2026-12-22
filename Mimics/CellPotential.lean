module

public import Mimics.GuardDecomposition
public import Mimics.ZetaDensity

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

def field (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) := cells n K (surplus N n K ρ S)
def drift (n K : ℕ) (b : ℕ → ℝ) := cells n K (extend n K b)
def noise (n K : ℕ) (e v : ℕ → ℝ) (y : ℝ) := drift n K e y + cells n K v y

theorem cells_meas (n K : ℕ) (f : ℕ → ℝ) : Measurable (cells n K f) :=
  (step_meas _).comp (measurable_id'.add_const _)

theorem positive_radius (n K : ℕ) : 0 < radius n K := by unfold radius; positivity

theorem field_bdd (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (n K : ℕ) (S : Finset ℤ) :
    BddData (radius n K) 2 (field N n K ρ S) :=
  ⟨(cells_meas _ _ _).aestronglyMeasurable,ae_of_all _ fun _ => surplus_bound hm _ _ _ _⟩

theorem radius_le (hn : n ≤ 2*N) (hk : K < N) : radius n K ≤ 3*N := by
  have h1 : (n:ℝ) ≤ 2*N := by exact_mod_cast hn
  have h2 : (K:ℝ)+1 ≤ N := by exact_mod_cast hk
  unfold radius;linarith

theorem field_bounds (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (S : Finset ℤ) :
    let R := radius n K
    let H := field N n K ρ S
    let Z := zetaD R H
    Integrable Z ∧ (∫ z, Z z) = 0 ∧ (∫ z, |Z z|) ≤ 24*N ∧
    (∀ z, R < |z| → |Z z| ≤ 8*√((N:ℝ)/(|z|-R)) ∧
      (2*R ≤ |z| → |Z z| ≤ 144*(N:ℝ)^2/|z|^2)) ∧
    (∀ x, |x| ≠ R → Integrable (fun z => Z z * log |x-z|) ∧
      (∫ z, Z z * log |x-z|) = potential R H x) ∧
    (∀ x, R < |x| → potential R H x = 0) := by
  have hr := positive_radius n K
  have hu := radius_le hn hk
  have hb := field_bdd hm n K S
  refine ⟨(zeta_mass hb).1,(zeta_mass hb).2,(zeta_tv hr hb).trans (by linarith),
      fun z hz => ?_,fun _ => zeta_log hb,fun _ => outside_zero hb⟩
  have hh := zeta_bound hr (by norm_num : (0:ℝ) ≤ 2) hb hz
  have ht := sub_pos.mpr hz
  have h0 : 0 < |z| := hr.trans hz
  have hp := pi_gt_three
  constructor
  · apply hh.1.trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    linarith
  · intro h1
    apply (hh.2 h1).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := pow_le_pow_left₀ hr.le hu 2
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith) (sq_nonneg (N:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg |z|),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg |z|)]

theorem potential_split (hh : BddData R A h) {b g : ℝ → ℝ}
    (hb : BddData R a b) (hg : BddData R t g) (he : ∀ y, h y = b y + g y) (hx : |x| < R) :
    potential R h x = (∫ y, b y * gain R x y ∂innerVol R) +
      ∫ y, g y * gain R x y ∂innerVol R := by
  rw [(interior_gain hh hx).2,←integral_add (interior_gain hb hx).1 (interior_gain hg hx).1]
  apply integral_congr_ae
  filter_upwards with y
  rw [he,add_mul]

end Mimics.Endpoint
