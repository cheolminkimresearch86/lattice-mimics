module
public import Mimics.RayRounding
public import Mimics.RootOrder
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint Scalar Pattern
set_option maxHeartbeats 1000000
variable {x : ℝ} {r L n K : ℕ} {S : Finset ℤ}

def innerPoly (Z : List ℝ) (x : ℝ) := (Z.map fun z => x-z).prod

theorem inner_step (m : ℕ → ℕ) (v : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    innerPoly (roots m v (k+1)) x = innerPoly (roots m v k) x * (x-v k)^(m k) := by
  simp [innerPoly,roots_more,List.prod_replicate]

theorem step_sign (m : ℕ → ℕ) (v : ℕ → ℝ) (hr : r ≤ L)
    (hl : ∀ k < r, v k ≤ x) (hu : ∀ k, r ≤ k → k < L → x ≤ v k) :
    0 ≤ (-1:ℝ)^(tally m 0 L - tally m 0 r) * innerPoly (roots m v L) x := by
  induction L,hr using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul]
    have h (k : ℕ) (hk : k ≤ r) : 0 ≤ innerPoly (roots m v k) x := by
      induction k with
      | zero => simp [roots_empty,innerPoly]
      | succ k ih =>
        rw [inner_step]
        apply mul_nonneg (ih (by omega))
        apply pow_nonneg
        exact sub_nonneg.mpr (hl k hk)
    exact h _ le_rfl
  | succ k hk ih =>
    have hh : tally m 0 r ≤ tally m 0 k := by
      clear ih hu
      induction k,hk using Nat.le_induction with
      | base => exact le_rfl
      | succ l _ ih => rw [tally_end];omega
    rw [inner_step,tally_end,zero_add,show tally m 0 k+m k-tally m 0 r =
      tally m 0 k-tally m 0 r+m k by omega,pow_add,mul_mul_mul_comm,←mul_pow]
    refine mul_nonneg (ih (fun l h h' => hu l h (by omega)))
      (pow_nonneg ?_ _)
    rw [neg_one_mul,neg_nonneg]
    exact sub_nonpos.mpr (hu k hk (by omega))

theorem even_steps (m : ℕ → ℕ) (v : ℕ → ℝ) (hr : r ≤ L)
    (hl : ∀ k < r, v k ≤ x) (hu : ∀ k, r ≤ k → k < L → x ≤ v k)
    (he : (roots m v L).length%2 = 0) (hp : tally m 0 r%2 = 0) :
    0 ≤ innerPoly (roots m v L) x := by
  rw [root_length] at he
  have h := step_sign m v hr hl hu
  rwa [even_sign (by omega),one_mul] at h

theorem inside_sign (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (i : ℤ) : 0 ≤ innerPoly (rootsInside n K S) i := by
  let U := augmented n K S
  let v := fun k : ℕ => (k:ℝ)-n-K
  by_cases hj : i ∈ S ∨ (n:ℝ)+K < |(i:ℝ)|
  case neg =>
    push Not at hj
    obtain ⟨k,hk',he,hx⟩ := core_index hj.2
    apply le_of_eq
    symm
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    refine ⟨(i:ℝ),?_,sub_self _⟩
    rw [rootsInside,root_mem]
    exact ⟨k,hk',fun h => hj.1 (he ▸ (inner_site hs ht hk hk').mp h),hx⟩
  have hL := roots_even hs ht hk
  rcases hj with hj|hj
  · obtain ⟨k,hk',he,hx⟩ := core_index ((window_abs (hs hj)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) K)))
    have hh := (aug_iff hk').mpr (by rwa [he])
    apply even_steps (inner U) v hk' _ _ hL
      (inner_targets (end_hit n K S) (hk.trans (lead_bounds hs ht).1)
        (by unfold Cuts.len;omega) hk'.le hh)
    · intro l hl
      unfold v;linarith [show (l:ℝ) ≤ k by exact_mod_cast (show l ≤ k by omega)]
    · intro l hl _
      unfold v;linarith [show (k:ℝ) ≤ l by exact_mod_cast (show k ≤ l by omega)]
  · rcases lt_abs.mp hj with h|h
    · apply even_steps (inner U) v le_rfl _ _ hL
      · rwa [rootsInside,root_length] at hL
      · intro k hk'
        exact (le_abs_self _).trans ((bounds_root hk').trans h.le)
      · intros;omega
    · apply even_steps (inner U) v (Nat.zero_le _) _ _ hL
      · simp [Scalar.tally]
      · intros;omega
      · intro k _ hk'
        unfold v
        linarith [(abs_le.mp (bounds_root hk')).1]

theorem inner_hit (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    {i : ℤ} (hi : i ∈ S) : 0 < innerPoly (rootsInside n K S) i := by
  refine lt_of_le_of_ne (inside_sign hs ht hk i) (Ne.symm (List.prod_ne_zero ?_))
  intro he
  obtain ⟨z,hz,hx⟩ := List.mem_map.mp he
  have h := selected_distance hs ht hk (T:=2*(radius n K+1)) (Y:=[]) (Z:=[])
    (by simp [OutsideLists]) (by linarith) hi
    (z:=z) (by simp [completeRoots,pairs,hz])
  rw [hx,abs_zero] at h
  linarith [h.1]

theorem inner_miss (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    {i : ℤ} (hi : |(i:ℝ)| ≤ (n:ℝ)+K) (hj : i ∉ S) :
    innerPoly (rootsInside n K S) i = 0 := by
  obtain ⟨k,hk',he,hx⟩ := core_index hi
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨(i:ℝ),?_,sub_self _⟩
  rw [rootsInside,root_mem]
  exact ⟨k,hk',fun h => hj (he ▸ (inner_site hs ht hk hk').mp h),hx⟩
end Mimics.Rays
