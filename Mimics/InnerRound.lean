module

public import Mimics.InnerMeasure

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

theorem inner_rounded_aux (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (S : Finset ℤ)
    (hj : j ≤ Cuts.len (n+K)) :
    Rounded (-(radius n K)) (cut n K j) (sigma N n K ρ S)
      (Scalar.roots (inner (augmented n K S)) (fun i => (i:ℝ)-n-K) j) := by
  induction j with
  | zero =>
    simp only [Scalar.roots_empty,cut,Nat.cast_zero,zero_sub]
    exact ⟨by simp,by intro f g _ _;simp [evalRoots]⟩
  | succ j ih =>
    rw [Scalar.roots_more]
    exact join_rounded (by unfold cut;linarith [Nat.cast_nonneg (α:=ℝ) j])
      (by unfold cut;rw [Nat.cast_succ];linarith) (sigma_int hm _ _ _ _ _) (sigma_int hm _ _ _ _ _)
      (ih (by omega)) (one_rounded hm S hj)

theorem inner_rounded (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (n K : ℕ) (S : Finset ℤ) :
    Rounded (-(radius n K)) (radius n K) (sigma N n K ρ S) (rootsInside n K S) := by
  have hh := inner_rounded_aux (n:=n) (K:=K) hm S le_rfl
  rw [cut,length_eq,show 2*radius n K-radius n K=radius n K by ring] at hh
  exact hh

def completeRoots (n K : ℕ) (S : Finset ℤ) (Y Z : List ℝ) :=
  pairs Y ++ rootsInside n K S ++ pairs Z

theorem total_even (hs : S ⊆ Pattern.win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (Y Z : List ℝ) : (completeRoots n K S Y Z).length%2 = 0 := by
  rw [completeRoots,List.length_append,List.length_append,pairs_length,pairs_length]
  have hh := roots_even hs ht hk
  omega

theorem sigma_pos (hp : ExteriorPos N n K ρ S) (hz : radius n K < |z|) :
    0 < sigma N n K ρ S z := by
  rw [sigma,adjustment,zeta_out hz]
  exact hp _ hz

def OutsideLists (R T : ℝ) (Y Z : List ℝ) :=
  (∀ z ∈ Y, z ∈ Set.Icc (-(T/2)) (-R)) ∧ (∀ z ∈ Z, z ∈ Set.Icc R (T/2))

theorem round_period (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hp : ExteriorPos N n K ρ S) (ht : radius n K < T/2) :
    ∃ Y Z : List ℝ, OutsideLists (radius n K) T Y Z ∧
      Budgeted (-(T/2)) (T/2) (sigma N n K ρ S) (completeRoots n K S Y Z) 4 := by
  have hi := sigma_int hm n K S
  obtain ⟨_,_,_,Y,_,hy,_,hl⟩ := spread_mass (neg_lt_neg ht) (hi _ _)
    (fun _ hz => (sigma_pos hp (lt_abs.mpr (Or.inr (by linarith [hz.2])))).le)
  obtain ⟨_,_,_,Z,_,hz,_,hr⟩ := spread_mass ht (hi _ _)
    (fun _ hv => (sigma_pos hp (lt_abs.mpr (Or.inl hv.1))).le)
  have hh := (inner_rounded hm n K S).exact
  have h1 := join_budget (neg_le_neg ht.le) (by linarith [positive_radius n K] :
    -radius n K ≤ radius n K) (hi _ _) (hi _ _) hl hh
  have h2 := join_budget (show -(T/2) ≤ radius n K by linarith [positive_radius n K])
    ht.le (hi _ _) (hi _ _) h1 hr
  rw [show (2:ℝ)+0+2=4 by norm_num] at h2
  exact ⟨Y,Z,⟨hy,hz⟩,h2⟩

end Mimics.Endpoint
