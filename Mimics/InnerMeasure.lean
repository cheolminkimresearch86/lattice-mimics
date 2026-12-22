module

public import Mimics.SpreadMass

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

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

def adjustment (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) :=
  zetaD (radius n K) (field N n K ρ S)

def sigma (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) (z : ℝ) :=
  density N ρ + adjustment N n K ρ S z

def cut (n K j : ℕ) := (j:ℝ)-radius n K

theorem sigma_int (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (n K : ℕ) (S : Finset ℤ) (p q : ℝ) :
    IntervalIntegrable (sigma N n K ρ S) volume p q :=
  intervalIntegrable_const.add ((zeta_mass (field_bdd hm n K S)).1.intervalIntegrable)

theorem sigma_cell (N : ℕ) (ρ : ℝ) (S : Finset ℤ) (hj : j < Cuts.len (n+K))
    (hu : u ∈ Set.Ioo (cut n K j) (cut n K (j+1))) :
    sigma N n K ρ S u = inner (augmented n K S) j := by
  obtain ⟨h0,h1⟩ := hu
  unfold cut at h0 h1
  have hv : (↑(j+1:ℕ):ℝ) ≤ 2 * radius n K := by rw [←length_eq];exact_mod_cast hj
  have hu' : |u| < radius n K := abs_lt.mpr
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith⟩
  have hf : ⌊u+radius n K⌋₊ = j := by
    rw [Nat.cast_succ] at h1
    rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) j])]
    exact ⟨by linarith,by linarith⟩
  rw [sigma,adjustment,zeta_in hu',field,cells,stepFn,hf,surplus]
  ring

theorem constant_piece (hp : p ≤ q) (he : ∀ u ∈ Set.Ioo p q, h u = a) :
    (∫ u in p..q, h u) = (q-p)*a := by
  rw [intervalIntegral.integral_of_le hp,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (show Set.EqOn h (fun _ => a) (Set.Ioo p q) from he),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_const,smul_eq_mul]

theorem one_rounded (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset ℤ) (hj : j < Cuts.len (n+K)) :
    Rounded (cut n K j) (cut n K (j+1)) (sigma N n K ρ S)
      (List.replicate (inner (augmented n K S) j) ((j:ℝ)-n-K)) := by
  have h1 : (j:ℝ)-n-K-cut n K j = 1/2 := by unfold cut radius;ring
  have h2 : cut n K (j+1) - ((j:ℝ)-n-K) = 1/2 := by unfold cut radius;push_cast;ring
  have hp : cut n K j ≤ (j:ℝ)-n-K := by linarith
  have hq : (j:ℝ)-n-K ≤ cut n K (j+1) := by linarith
  have hc {u : ℝ} := sigma_cell (u:=u) N ρ S hj
  apply rounded_median hp hq (sigma_int hm _ _ _ _ _) (fun u hu => by
    rw [hc hu];positivity) (inner_cap _ _)
  · rw [constant_piece hp (fun u hu => hc ⟨hu.1,hu.2.trans_le hq⟩),h1];ring
  · rw [constant_piece hq (fun u hu => hc ⟨hp.trans_lt hu.1,hu.2⟩),h2];ring

end Mimics.Endpoint
