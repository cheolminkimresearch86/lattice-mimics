module

public import Mimics.CellPotential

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

structure ComponentData (N n K : ℕ) (H c C : ℝ) (b e v : ℕ → ℝ) : Prop where
  large : Cuts.Large N n H
  guards : 2 ≤ K
  pos : 0 < C
  prof : ∀ j < Cuts.len n, 0 ≤ b j ∧ b j ≤ C*Cuts.profile N n H j
  central : c*H*√(N:ℝ) ≤ Cuts.mass b (n-n/2) (2*(n/2)+1)
  rings : ∀ side, ∀ r : ℕ, √(N:ℝ) ≤ r → 4*r ≤ N →
    c*√(r:ℝ) ≤ Cuts.mass (Cuts.face (Cuts.len n) side b) r r
  fluct : Cuts.ErrorBounds N (Cuts.len n) C e
  cap : ∀ j < Cuts.len n, |e j| ≤ 1+2*C
  small : ∀ j, |v j| ≤ 3
  primitive : ∀ x y, |x| ≤ radius n K → |y| ≤ radius n K →
    |∫ t in x..y, cells n K v t| ≤ 22+12*(K:ℝ)

theorem drift_bdd (ha : 0 ≤ A) (hb : ∀ j < Cuts.len n, |b j| ≤ A) (K : ℕ) :
    BddData (radius n K) A (drift n K b) := by
  refine ⟨(cells_meas _ _ _).aestronglyMeasurable,ae_of_all _ fun x => ?_⟩
  unfold drift cells stepFn extend
  split
  · exact hb _ (by omega)
  · simpa

theorem components_bdd (h : ComponentData N n K H c C b e v) :
    BddData (radius n K) (2*C) (drift n K b) ∧
    BddData (radius n K) (4+2*C) (noise n K e v) := by
  have hp := h.pos
  have he := drift_bdd (by positivity : 0 ≤ 1+2*C) h.cap K
  refine ⟨drift_bdd (by positivity) (fun j hj => ?_) K,
    he.1.add (cells_meas n K v).aestronglyMeasurable,?_⟩
  · rw [abs_of_nonneg (h.prof j hj).1,mul_comm 2 C]
    exact (h.prof j hj).2.trans (mul_le_mul_of_nonneg_left (Cuts.profile_bounds h.large j).2 hp.le)
  filter_upwards [he.2] with x hx
  have hu : |cells n K v x| ≤ 3 := h.small _
  exact (abs_add_le _ _).trans (by linarith)

theorem field_components (h : Cuts.Large N n H) (hk : 2 ≤ K) (hc : 0 < C)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hel : Eligible N n H ρ c C S) :
    let R := radius n K
    let v := residual N n K ρ S
    let f := field N n K ρ S
    ∃ b e : ℕ → ℝ, ComponentData N n K H c C b e v ∧
      (∀ y, f y = drift n K b y + noise n K e v y) ∧
      (∀ x, |x| < R → potential R f x =
        (∫ y, drift n K b y * gain R x y ∂innerVol R) +
        ∫ y, noise n K e v y * gain R x y ∂innerVol R) ∧
      (∀ z, R < |z| → correction R f z =
        correction R (drift n K b) z + correction R (noise n K e v) z) := by
  obtain ⟨_,_,_,hv,b,e,hd,hb,hc1,hr,he,hs,_⟩ := inner_data h hk hc hρ hm hel
  have hcap : ∀ j < Cuts.len n, |e j| ≤ 1+2*C := by
    intro j hj
    have hu := hd j hj
    have h1 := signal_range S hj
    have h2 := (hb j hj).2.trans (mul_le_mul_of_nonneg_left (Cuts.profile_bounds h j).2 hc.le)
    rw [abs_le]
    constructor <;> linarith only [hu,h1.1,h1.2,h2,hρ.1,hρ.2,(hb j hj).1,hc]
  have hl : ComponentData N n K H c C b e (residual N n K ρ S) :=
    ⟨h,hk,hc,hb,hc1,hr,he,hcap,residual_bound hm hρ n K S,hv⟩
  have hd' : ∀ y, field N n K ρ S y = drift n K b y + noise n K e (residual N n K ρ S) y :=
    fun y => (hs y).trans (add_assoc _ _ _)
  obtain ⟨h1,h2⟩ := components_bdd hl
  refine ⟨b,e,hl,hd',fun _ => potential_split (field_bdd hm n K S) h1 h2 hd',?_⟩
  intro z hz
  have hp := positive_radius n K
  unfold correction
  rw [←integral_add (corr_int hp h1 hz) (corr_int hp h2 hz)]
  apply integral_congr_ae
  filter_upwards with y
  rw [hd',add_mul]

end Mimics.Endpoint
