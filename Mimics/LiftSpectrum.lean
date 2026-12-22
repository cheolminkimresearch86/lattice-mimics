module

public import Mimics.LiftClasses

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

open UnitAddTorus

def boxModes (r H : ℕ) : Finset (Sites r) :=
  Fintype.piFinset fun _ => Icc (-(H:ℤ)) H

theorem boxModes_iff (k : Sites r) : k ∈ boxModes r H ↔ ∀ i, |k i| ≤ H := by
  simp [boxModes,Fintype.mem_piFinset,abs_le]

def turnPhase (j : Fin M) (θ : ℝ) (k : Sites r) :=
  ∏ i, wave (2 * (k i:ℝ) * (π*(θ-j.val)/M))

theorem anchor_wave (j : Fin M) (θ : ℝ) (q : Fin r → Fin M) (k : Sites r) :
    mFourier k (tor (anchor j θ q)) = turnPhase j θ k * test k q := by
  change (∏ i, _root_.fourier (k i) ((anchor j θ q i : ℝ) : UnitAddCircle)) = _
  rw [turnPhase,test,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mode,tone,←wave_add,wave,fourier_coe_apply]
  unfold anchor angle
  push_cast
  congr 1
  ring

theorem class_expansion (ha : 0 < a) (hm : 0 < M) (θ : ℝ)
    {b : ℝ} {F : SchwartzMap (Coordinates r) ℂ} (hf : Box b F)
    (hB : 0 < B) (hL : 0 < L) (hb : a*M*b ≤ B*L) (j : Fin M) :
    ∃ d : Sites r → ℂ, ∀ q, perClass ha hm θ F j q =
      ∑ k ∈ boxModes r (band B L), d k * test k q := by
  have hd := mul_pos ha (Nat.cast_pos.mpr hm)
  let g := dilated F (a*M) hd
  obtain ⟨G,hg⟩ := descends g.continuous (decayCost_nn g) (radial_bound g)
  have hz (k : Sites r) (hk : k ∉ boxModes r (band B L)) : mFourierCoeff G k = 0 := by
    rw [boxModes_iff] at hk
    push Not at hk
    obtain ⟨i,hi⟩ := hk
    have he := mt (band_spec hB hL (k i)).mpr (not_le.mpr hi)
    rw [spectrum g.integrable hg]
    exact dilated_band hf hd i _ (hb.trans (not_lt.mp he))
  have hs : Summable (mFourierCoeff G) := summable_of_ne_finset_zero hz
  refine ⟨fun k => mFourierCoeff G k * turnPhase j θ k,fun q => ?_⟩
  have he := hasSum_mFourier_series_apply_of_summable hs (tor (anchor j θ q))
  rw [hg] at he
  have ht : HasSum (fun k => mFourierCoeff G k • mFourier k (tor (anchor j θ q)))
      (∑ k ∈ boxModes r (band B L), mFourierCoeff G k • mFourier k (tor (anchor j θ q))) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hz k hk,zero_smul])
  exact (he.unique ht).trans (sum_congr rfl fun k _ => by rw [smul_eq_mul,anchor_wave,mul_assoc])

end Mimics.Quad
