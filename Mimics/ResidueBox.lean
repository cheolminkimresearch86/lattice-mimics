module

public import Mimics.ResidueSpec

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


def box (e : ℤ) (n : ℕ) := Icc (e - (n:ℤ)) (e + (n:ℤ))
def pole (e j : ℤ) := ((e:ℝ)-j)⁻¹

theorem shell_sum (e : ℤ) (n : ℕ) (g : ℤ → ℝ) :
    ∑ j ∈ box e (n+1), g j =
      g (e-((n:ℤ)+1)) + (g (e+((n:ℤ)+1)) + ∑ j ∈ box e n, g j) := by
  have he : box e (n+1) = insert (e-(n+1:ℤ)) (insert (e+(n+1:ℤ)) (box e n)) := by
    ext j
    simp only [box,mem_Icc,mem_insert]
    omega
  rw [he,sum_insert,sum_insert] <;> simp [box]; omega

theorem antisym (e : ℤ) (n : ℕ) : ∑ j ∈ box e n, pole e j = 0 := by
  induction n with
  | zero => simp [box,pole]
  | succ n ih =>
    rw [shell_sum,ih]; simp [pole]
    rw [show (-1:ℝ) + -↑n = -(↑n + 1) by ring,inv_neg,add_neg_cancel]

theorem box_sq (e : ℤ) (n : ℕ) : ∑ j ∈ box e n, pole e j ^2 < 7/2 := by
  have step (t : ℕ) : ∑ j ∈ box e (t+1), pole e j ^2 =
      2 * ((t:ℝ)+1)⁻¹^2 + ∑ j ∈ box e t, pole e j ^2 := by
    rw [shell_sum]
    simp [pole]
    ring
  have hz : ∑ j ∈ box e 0, pole e j ^2 = 0 := by simp [box,pole]
  have ho : ∑ j ∈ box e 1, pole e j ^2 = 2 := by
    rw [step 0,hz]; norm_num
  have hu (t : ℕ) (ht : 2 ≤ t) :
      ∑ j ∈ box e t, pole e j ^2 ≤ 7/2 - 2/(t:ℝ) := by
    induction t,ht using Nat.le_induction with
    | base => rw [step 1,ho];norm_num
    | succ t ht ih =>
      rw [step,Nat.cast_succ]
      have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
      have h : 2 * ((t:ℝ)+1)⁻¹^2 ≤ 2/(t:ℝ) - 2/((t:ℝ)+1) := by
        field_simp
        linarith
      linarith
  by_cases h : 2 ≤ n
  · have h' : 0 < n := by omega
    exact (hu n h).trans_lt (sub_lt_self _ (by positivity))
  have h' : n ≤ 1 := by omega
  interval_cases n
  · rw [hz]; norm_num
  · rw [ho]; norm_num

theorem box_exists (e : ℤ) (D : Finset ℤ) : ∃ n, D ⊆ box e n := by
  refine ⟨D.sup (fun j => (e-j).natAbs),fun j hj => mem_Icc.mpr ?_⟩
  have hh := le_sup (s:=D) (f:=fun i => (e-i).natAbs) hj
  omega

theorem pole_sq (D : Finset ℤ) (e : ℤ) : ∑ j ∈ D, pole e j ^2 < 7/2 := by
  obtain ⟨n,h⟩ := box_exists e D
  exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans_lt (box_sq e n)

end Mimics.Pattern
