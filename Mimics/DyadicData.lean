module

public import Mimics.FieldComponents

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


/-- Keep only powers of two. No auxiliary nonzero start is required. -/
def DyadicRadius (r : ℕ) := ∃ i : ℕ, r = 2^i

def DyadicEligible (N n : ℕ) (H ρ c C : ℝ) (S : Finset ℤ) :=
  S ⊆ Pattern.win n ∧ S.Nonempty ∧
  ∃ b e : ℕ → ℝ,
    (∀ j < Cuts.len n, signal n S j - ρ = b j + e j) ∧
    (∀ j < Cuts.len n, 0 ≤ b j ∧ b j ≤ C * Cuts.profile N n H j) ∧
    c*H*√(N:ℝ) ≤ Cuts.mass b (n-n/2) (2*(n/2)+1) ∧
    (∀ side, ∀ r : ℕ, DyadicRadius r → √(N:ℝ) ≤ r → 4*r ≤ N →
      c*√(r:ℝ) ≤ Cuts.mass (Cuts.face (Cuts.len n) side b) r r) ∧
    Cuts.ErrorBounds N (Cuts.len n) C e

theorem eligible_dyadic (h : Eligible N n H ρ c C S) : DyadicEligible N n H ρ c C S := by
  obtain ⟨hs,ht,_,b,e,hd,hb,hm,hr,he⟩ := h
  exact ⟨hs,ht,b,e,hd,hb,hm,fun side r _ => hr side r,he⟩

/-- The zero-coefficient projection reuses the CP54 fluctuation bounds.
The positive mass inequalities are retained separately. -/
structure DyadicData (N n K : ℕ) (H c C : ℝ) (b e v : ℕ → ℝ) : Prop where
  core : ComponentData N n K H 0 C b e v
  central : c*H*√(N:ℝ) ≤ Cuts.mass b (n-n/2) (2*(n/2)+1)
  rings : ∀ side, ∀ r : ℕ, DyadicRadius r → √(N:ℝ) ≤ r → 4*r ≤ N →
    c*√(r:ℝ) ≤ Cuts.mass (Cuts.face (Cuts.len n) side b) r r

theorem dyadic_components (h : Cuts.Large N n H) (hk : 2 ≤ K) (hc : 0 < C)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hel : DyadicEligible N n H ρ c C S) :
    let R := radius n K
    let v := residual N n K ρ S
    let f := field N n K ρ S
    ∃ b e : ℕ → ℝ, DyadicData N n K H c C b e v ∧
      (∀ y, f y = drift n K b y + noise n K e v y) ∧
      (∀ x, |x| < R → potential R f x =
        (∫ y, drift n K b y * gain R x y ∂innerVol R) +
        ∫ y, noise n K e v y * gain R x y ∂innerVol R) ∧
      (∀ z, R < |z| → correction R f z =
        correction R (drift n K b) z + correction R (noise n K e v) z) := by
  obtain ⟨hS,ht,b,e,hd,hb,hc1,hr,he⟩ := hel
  have hN : 1 ≤ N := by
    have h1 := h.room
    by_contra! h0
    rw [show N = 0 by omega,Nat.cast_zero,sqrt_zero] at h1
    linarith [h.pos]
  have hcen : 0*H*√(N:ℝ) ≤ Cuts.mass b (n-n/2) (2*(n/2)+1) := by
    rw [zero_mul,zero_mul,Cuts.mass]
    apply Finset.sum_nonneg
    intro i hi
    have := (Finset.mem_Ico.mp hi).2
    exact (hb i (by unfold Cuts.len; omega)).1
  have hr0 (side : Bool) (r : ℕ) (_ : √(N:ℝ) ≤ r) (_ : 4*r ≤ N) :
      (0:ℝ)*√(r:ℝ) ≤ Cuts.mass (Cuts.face (Cuts.len n) side b) r r := by
    rw [zero_mul,Cuts.mass]
    apply Finset.sum_nonneg
    intro i _
    unfold Cuts.face Cuts.rotate
    split
    · exact (hb _ (by split <;> omega)).1
    · exact le_rfl
  have hcap : ∀ j < Cuts.len n, |e j| ≤ 1+2*C := by
    intro j hj
    have hu := hd j hj
    have h1 := signal_range S hj
    have h2 := (hb j hj).2.trans (mul_le_mul_of_nonneg_left (Cuts.profile_bounds h j).2 hc.le)
    rw [abs_le]
    constructor <;> linarith only [hu,h1.1,h1.2,h2,hρ.1,hρ.2,(hb j hj).1,hc]
  have hl : DyadicData N n K H c C b e (residual N n K ρ S) :=
    ⟨⟨h,hk,hc,hb,hcen,hr0,he,hcap,residual_bound hm hρ n K S,
       fun _ _ => inner_primitive hS ht hk hN h.upper hm hρ⟩,hc1,hr⟩
  have hd' : ∀ y, field N n K ρ S y = drift n K b y + noise n K e (residual N n K ρ S) y :=
    fun y => (discrete_split hd N K ⌊y+radius n K⌋₊).trans (add_assoc _ _ _)
  obtain ⟨h1,h2⟩ := components_bdd hl.core
  refine ⟨b,e,hl,hd',fun _ => potential_split (field_bdd hm n K S) h1 h2 hd',?_⟩
  intro z hz
  have hp := positive_radius n K
  unfold correction
  rw [←integral_add (corr_int hp h1 hz) (corr_int hp h2 hz)]
  apply integral_congr_ae
  filter_upwards with y
  rw [hd',add_mul]

end Mimics.Endpoint
