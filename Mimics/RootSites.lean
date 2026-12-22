module

public import Mimics.RootSigns
public import Mimics.RaySine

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

theorem exterior_cases (i : ℤ) (n K : ℕ) :
    |(i:ℝ)| ≤ (n:ℝ)+K ∨ radius n K+1/2 ≤ |(i:ℝ)| := by
  rcases le_or_gt |i| ((n:ℤ)+K) with h|h
  · left;exact_mod_cast h
  right
  have h1 : (n:ℝ)+K+1 ≤ |(i:ℝ)| := by exact_mod_cast h
  unfold radius;linarith

theorem core_index (hi : |(i:ℝ)| ≤ (n:ℝ)+K) :
    ∃ k < Cuts.len (n+K), (k:ℤ)-(n+K:ℕ)=i ∧ (k:ℝ)-n-K=i := by
  have h : |i| ≤ (n:ℤ)+K := by exact_mod_cast hi
  rw [abs_le] at h
  let k := (i+(n+K:ℕ)).toNat
  have he : (k:ℤ)-(n+K:ℕ)=i := by unfold k;omega
  refine ⟨k,by unfold k Cuts.len;omega,he,?_⟩
  rw [sub_sub];exact_mod_cast he

theorem bounds_root (hk : k < Cuts.len (n+K)) :
    |(k:ℝ)-n-K| ≤ (n:ℝ)+K := by
  have hb : (k:ℝ) ≤ 2*((n:ℝ)+K) := by
    exact_mod_cast (show k ≤ 2*(n+K) by unfold Cuts.len at hk;omega)
  rw [abs_le];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem core_zero (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hi : |(i:ℝ)| ≤ (n:ℝ)+K) (hj : i ∉ S) (M : ℕ) (Y Z : List ℝ) :
    mask M (completeRoots n K S Y Z) i = 0 := by
  obtain ⟨k,hk',he,hx⟩ := core_index hi
  apply mask_vanish
  rw [completeRoots,List.mem_append,List.mem_append,rootsInside,root_mem]
  exact Or.inl (Or.inr ⟨k,hk',fun h => hj (he ▸ (inner_site hs ht hk hk').mp h),hx⟩)

theorem window_abs (hi : i ∈ win n) : |(i:ℝ)| ≤ (n:ℝ) := by
  rw [abs_le];exact_mod_cast mem_win.mp hi

theorem pairs_iff : z ∈ pairs Y ↔ z ∈ Y := by
  simp [pairs]

theorem selected_distance (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hy : OutsideLists (radius n K) T Y Z) (hr : radius n K < T/2)
    (hi : i ∈ S) (hz : z ∈ completeRoots n K S Y Z) :
    1 ≤ |(i:ℝ)-z| ∧ |(i:ℝ)-z| ≤ T-1 := by
  have ha := window_abs (hs hi)
  have hK : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hb := abs_le.mp ha
  rw [completeRoots,List.mem_append,List.mem_append,pairs_iff,pairs_iff,rootsInside,root_mem] at hz
  unfold radius at *
  rcases hz with (hy'|⟨k,hk',hm,rfl⟩)|hz'
  · have hx := hy.1 z hy'
    rw [abs_of_nonneg (by linarith [hx.2] : 0 ≤ (i:ℝ)-z)]
    constructor <;> linarith [hx.1,hx.2]
  · have hn : i-((k:ℤ)-(n+K:ℕ)) ≠ 0 := by
      intro h
      apply hm
      rw [inner_site hs ht hk hk',← sub_eq_zero.mp h]
      exact hi
    constructor
    · rw [sub_sub (k:ℝ) (n:ℝ) (K:ℝ)]
      exact_mod_cast Int.one_le_abs hn
    exact (abs_sub _ _).trans (by linarith [bounds_root hk'])
  · have hx := hy.2 z hz'
    rw [abs_of_nonpos (by linarith [hx.1] : (i:ℝ)-z ≤ 0)]
    constructor <;> linarith [hx.1,hx.2]

end Mimics.Endpoint
