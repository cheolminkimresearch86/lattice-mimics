module

public import Mimics.GuardSites

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {N n m D K j l k : ℕ} {S : Finset ℤ} {H ρ c C : ℝ}

open Scalar
variable {L i r : ℕ} {U : Finset (Fin (L+1))}

theorem inner_tally (he : Scalar.hit U L = true) (hl : 2 ≤ lead U) (i r : ℕ) :
    tally (inner U) i r + (if i ≤ lead U-1 ∧ lead U-1 < i+r then extra U (lead U) else 0) =
    tally (mult U) i r + (if i = 0 ∧ 0 < r then extra U (lead U) else 0) := by
  have h := sum_congr (s₁:=range r) rfl fun k _ => inner_move he hl (i+k)
  have hx (t : ℕ) : (∑ k ∈ range r, if i+k=t then extra U (lead U) else 0) =
      if i ≤ t ∧ t < i+r then extra U (lead U) else 0 := by
    by_cases ht : i ≤ t
    · have hh (k : ℕ) : i+k=t ↔ k=t-i := by omega
      simp only [hh,sum_ite_eq',mem_range]
      split_ifs <;> omega
    · simp [ht,show ∀ k : ℕ, i+k ≠ t from by intros;omega]
  rw [sum_add_distrib,sum_add_distrib,hx,hx] at h
  simp only [show (i ≤ 0 ∧ 0 < i+r) ↔ i = 0 ∧ 0 < r by omega] at h
  exact h

theorem inner_cap (U : Finset (Fin (L+1))) (j : ℕ) : inner U j ≤ 2 := by
  have := extra_le U (lead U)
  have := extra_le U (j+1)
  simp only [inner,mult]
  split_ifs <;> omega

theorem inner_zero (he : Scalar.hit U L = true) (hl : 2 ≤ lead U)
    (hj : j ≤ L) (hh : Scalar.hit U j = true) : inner U j = 0 := by
  have := (lead_spec he).2.2 j hj hh
  simp [inner,mult,hh,show j ≠ 0 by omega,show j+1 ≠ lead U by omega]

theorem inner_positive (hh : Scalar.hit U j = false) : 1 ≤ inner U j := by
  simp only [inner,mult,hh,Bool.false_eq_true,ite_false]
  split_ifs <;> omega

theorem inner_gap (he : Scalar.hit U L = true)
    (hg : Gap U i r) (hi : i ≤ L) (hk : 0 < k) (hu : k < r) :
    inner U (i+k) = 1 + if k+1 = r then 1-r%2 else 0 := by
  have := (lead_spec he).2.2 _ hi hg.2.1
  rw [inner,ite_eq_right (by omega),ite_eq_right (by omega),gap_root U hg hk hu]

theorem inner_targets (he : Scalar.hit U L = true) (hl : 2 ≤ lead U) (hL : (L+1)%2 = 0)
    (hj : j ≤ L) (hh : Scalar.hit U j = true) : tally (inner U) 0 (j+1) % 2 = 0 := by
  have hx := (lead_spec he).2.2 j hj hh
  have hm := inner_tally he hl 0 (j+1)
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at hm
  have h0 := (sizes U hL).2.1
  have h1 := (target_parity U he).2
  have h2 := (target_parity U hh).2
  omega

theorem inner_even (he : Scalar.hit U L = true) (hl : 2 ≤ lead U) (hL : (L+1)%2 = 0) :
    tally (inner U) 0 L % 2 = 0 := by
  have ht := inner_targets he hl hL le_rfl he
  rwa [tally_end,zero_add,inner_zero he hl le_rfl he,add_zero] at ht

def rootsInside (n K : ℕ) (S : Finset ℤ) :=
  roots (inner (augmented n K S)) (fun i => (i:ℝ)-n-K) (Cuts.len (n+K))

theorem roots_even (hs : S ⊆ win n) (ht : S.Nonempty) (hK : 2 ≤ K) :
    (rootsInside n K S).length%2 = 0 := by
  rw [rootsInside,root_length]
  exact inner_even (end_hit n K S) (hK.trans (lead_bounds hs ht).1) (by unfold Cuts.len;omega)

theorem inner_site (hs : S ⊆ win n) (ht : S.Nonempty) (hK : 2 ≤ K)
    (hj : j < Cuts.len (n+K)) :
    inner (augmented n K S) j = 0 ↔ (j:ℤ)-(n+K:ℕ) ∈ S := by
  rw [←aug_iff hj]
  refine ⟨fun hz => ?_,inner_zero (end_hit n K S) (hK.trans (lead_bounds hs ht).1) hj.le⟩
  cases he : Scalar.hit (augmented n K S) j
  · have := inner_positive he;omega
  · rfl

end Mimics.Endpoint
