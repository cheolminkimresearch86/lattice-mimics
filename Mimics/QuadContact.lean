module

public import Mimics.QuadLabels

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


variable {V : (Fin t → Fin M) → Fin M → ℝ}

def pairs (z : Fin L → Fin M) : ℝ :=
  ∑ j, (occ z j : ℝ) * ((occ z j : ℝ) - 1)

def meanPairs (s : ℕ) (V : (Fin t → Fin M) → Fin M → ℝ) :=
  ∑ x, ∑ y : Fin s → Fin M, joint V x y * pairs (Fin.append x y)

theorem pairs_nn (z : Fin L → Fin M) : 0 ≤ pairs z := by
  apply sum_nonneg
  intro j _
  by_cases h : occ z j = 0
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

theorem pair_formula (x : Fin t → Fin M) (y : Fin s → Fin M)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    pairs (Fin.append x y) = 2 * ∑ j ∈ sitesOf y, if j ∈ sitesOf x then (1:ℝ) else 0 := by
  have ee : sitesOf y = univ.filter (fun j => j ∈ sitesOf y) := by ext; simp
  rw [pairs,ee,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [occ_split,occ_simple x hx,occ_simple y hy]
  split_ifs <;> norm_num

theorem pair_cap (x : Fin t → Fin M) (y : Fin s → Fin M) (h : joint V x y ≠ 0) :
    pairs (Fin.append x y) ≤ 2 * (s:ℝ) := by
  obtain ⟨hx,hy⟩ := joint_simple x y h
  rw [pair_formula x y hx hy]
  gcongr
  calc
    _ ≤ ∑ _ ∈ sitesOf y, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp [(full_sites y).mpr hy]

theorem expected_cap (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x)) :
    meanPairs s V ≤ 2 * (s:ℝ) := by
  calc
    _ ≤ ∑ x, ∑ y : Fin s → Fin M, joint V x y * (2 * (s:ℝ)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : joint V x y = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (pair_cap x y h) (joint_nn _ (hv x).nn y)
    _ = _ := by simp only [← sum_mul,joint_norm hm hl hv,one_mul]

theorem positive_hit (hv : ∀ x, Rule H s x (V x))
    (x : Fin t → Fin M) (y : Fin s → Fin M) (h : 0 < joint V x y)
    (j : Fin M) (hj : j ∈ sitesOf x) (hk : j ∈ sitesOf y) :
    0 < meanPairs s V := by
  have hn (a : Fin t → Fin M) (b : Fin s → Fin M) :=
    mul_nonneg (joint_nn a (hv a).nn b) (pairs_nn (Fin.append a b))
  apply sum_pos' (fun a _ => sum_nonneg fun b _ => hn a b)
  refine ⟨x,mem_univ _,sum_pos' (fun b _ => hn _ b) ⟨y,mem_univ _,mul_pos h ?_⟩⟩
  obtain ⟨hx,hy⟩ := joint_simple x y h.ne'
  rw [pair_formula x y hx hy]
  exact mul_pos two_pos (sum_pos' (fun i _ => by split <;> norm_num)
    ⟨j,hk,by simp [hj]⟩)

end Mimics.Quad
