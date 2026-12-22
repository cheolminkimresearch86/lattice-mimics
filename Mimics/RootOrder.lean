module

public import Mimics.RootSites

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

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

theorem inside_sign (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hr : radius n K < M/2) (hi : |(i:ℝ)| ≤ M/2)
    (hj : i ∈ S ∨ (n:ℝ)+K < |(i:ℝ)|) : 0 ≤ mask M (rootsInside n K S) i := by
  let U := augmented n K S
  let v := fun k : ℕ => (k:ℝ)-n-K
  have hb : ∀ k < Cuts.len (n+K), |(i:ℝ)-v k| < M := by
    intro k hk'
    apply lt_of_le_of_lt (abs_sub _ _)
    unfold radius at hr
    unfold v;linarith [bounds_root hk']
  have hL := roots_even hs ht hk
  rcases hj with hj|hj
  · obtain ⟨k,hk',he,hx⟩ := core_index ((window_abs (hs hj)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) K)))
    have hh := (aug_iff hk').mpr (by rwa [he])
    apply even_steps (inner U) v hk' hb _ _ hL
      (inner_targets (end_hit n K S) (hk.trans (lead_bounds hs ht).1)
        (by unfold Cuts.len;omega) hk'.le hh)
    · intro l hl
      unfold v;linarith [show (l:ℝ) ≤ k by exact_mod_cast (show l ≤ k by omega)]
    · intro l hl _
      unfold v;linarith [show (k:ℝ) ≤ l by exact_mod_cast (show k ≤ l by omega)]
  · rcases lt_abs.mp hj with h|h
    · apply even_steps (inner U) v le_rfl hb _ _ hL
      · rwa [rootsInside,root_length] at hL
      · intro k hk'
        exact (le_abs_self _).trans ((bounds_root hk').trans h.le)
      · intros;omega
    · apply even_steps (inner U) v (Nat.zero_le _) hb _ _ hL
      · simp [Scalar.tally]
      · intros;omega
      · intro k _ hk'
        unfold v
        linarith [(abs_le.mp (bounds_root hk')).1]

theorem root_period (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hm : 0 < M) (Y Z : List ℝ) :
    Function.Periodic (mask M (completeRoots n K S Y Z)) (M:ℝ) :=
  degree_periodic hm (mask_degree M _ (total_even hs ht hk Y Z))

theorem lattice_sign (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hm : 0 < M) (hr : radius n K < M/2) (Y Z : List ℝ) (i : ℤ) :
    0 ≤ mask M (completeRoots n K S Y Z) i := by
  obtain ⟨j,hj,he⟩ := move_to_period hm (root_period hs ht hk hm Y Z) i
  rw [←he]
  by_cases hx : j ∈ S ∨ (n:ℝ)+K < |(j:ℝ)|
  · have h := mul_nonneg (mul_nonneg (paired M j Y) (inside_sign hs ht hk hr hj hx))
      (paired M j Z)
    simpa only [completeRoots,mask,List.map_append,List.prod_append] using h
  push Not at hx
  exact (core_zero hs ht hk hx.2 hx.1 M Y Z).ge

end Mimics.Endpoint
