module

public import Mimics.ScalarTests
public import Mimics.ScalarSigns

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M D : ℕ} {T : Finset (Fin M)} {w v : Fin M → ℝ}

theorem confined (he : M%2 = 0) (hw : OnComplement T w) (hd : M - oddCount T ≤ 2*D)
    (hv : ∀ j, 0 ≤ v j) (h : Match D w v) : ∀ j ∈ T, v j = 0 := by
  have hz := low_test h (low T) (by rw [low,root_length]; exact (sizes T he).2.1)
    (by rwa [low_size T he])
  let f (j : Fin M) := (v j - w j) * (signLow T * mask M (low T) j.val)
  have hf (j : Fin M) (_ : j ∈ univ) : 0 ≤ f j := by
    by_cases ht : j ∈ T
    · unfold f
      rw [hw.1 _ ht,sub_zero]
      exact mul_nonneg (hv j) (low_pos T he ht).le
    · simp [f,low_zero T ht]
  have hs : ∑ j, f j = 0 := by
    rw [← mul_zero (signLow T),← hz,mul_sum]
    exact sum_congr rfl fun j _ => by dsimp [f];ring
  intro j hj
  have h0 := (sum_eq_zero_iff_of_nonneg hf).mp hs j (mem_univ _)
  unfold f at h0
  rw [hw.1 _ hj,sub_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_right (low_pos T he hj).ne'

/-- Move each copy of one root to a fixed target. This leaves the degree
unchanged and gives an interpolation test on the complement. -/
def shifted (T : Finset (Fin M)) (i r : Fin M) :=
  (low T).map fun z => if z = (i.val:ℝ) then (r.val:ℝ) else z

theorem shifted_off {i r j : Fin M} (hj : j ∉ T) (hne : j ≠ i) :
    mask M (shifted T i r) j.val = 0 := by
  have hh : (j.val:ℝ) ≠ i.val := by exact_mod_cast (Fin.val_ne_of_ne hne)
  apply mask_vanish
  exact List.mem_map.mpr ⟨_,low_missing T hj,ite_eq_right hh⟩

theorem at_point {Z : List ℝ} {i : Fin M}
    (h : ∀ z ∈ Z, ∃ j : Fin M, (j.val:ℝ) = z ∧ j ≠ i) : mask M Z i.val ≠ 0 := by
  induction Z with
  | nil => simp [mask_nil]
  | cons z l ih =>
    obtain ⟨j,rfl,hj⟩ := h z List.mem_cons_self
    rw [mask_cons]
    refine mul_ne_zero ?_ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    apply sin_angle_ne
    · rw [abs_sub_lt_iff]
      have hi' : (i.val:ℝ) < M := by exact_mod_cast i.isLt
      have hj' : (j.val:ℝ) < M := by exact_mod_cast j.isLt
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
    · apply sub_ne_zero.mpr
      exact_mod_cast Fin.val_ne_of_ne hj.symm

theorem shifted_at {i r : Fin M} (hi : i ∉ T) (hr : r ∈ T) :
    mask M (shifted T i r) i.val ≠ 0 := by
  apply at_point
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  split
  · exact ⟨r,rfl,fun h => hi (h ▸ hr)⟩
  next hn =>
    rw [low,root_mem] at hz
    obtain ⟨k,hk,_,rfl⟩ := hz
    refine ⟨⟨k,hk⟩,rfl,?_⟩
    intro hh
    have he : k = i.val := congrArg Fin.val hh
    exact hn (by rw [he])

theorem recover (he : M%2 = 0) (ht : T.Nonempty) (hw : OnComplement T w)
    (hd : M - oddCount T ≤ 2*D) : Determined D w := by
  obtain ⟨r,hr⟩ := ht
  intro v hv h
  have hc := confined he hw hd hv h
  funext i
  by_cases hi : i ∈ T
  · rw [hw.1 _ hi,hc _ hi]
  have hs : (shifted T i r).length = (low T).length := List.length_map _
  have hz := low_test h (shifted T i r)
    (by rw [hs,low,root_length];exact (sizes T he).2.1)
    (by rwa [hs,low_size T he])
  rw [sum_eq_single i] at hz
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (shifted_at hi hr))
  · intro j _ hn
    by_cases hj : j ∈ T
    · simp [hw.1 _ hj,hc _ hj]
    · rw [shifted_off hj hn,mul_zero]
  · simp

end Mimics.Scalar
