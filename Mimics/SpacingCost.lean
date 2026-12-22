module

public import Mimics.BondDecay

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] {M q : ℕ}
omit [Fintype ι] in
theorem spaced_sum {S : Finset ι} (f : ι → ℝ) (a : ι → ℕ) (hq : 0<q)
    (ha : ∀ j ∈ S, q ≤ a j ∧ a j ≤ M)
    (hs : ∀ j ∈ S, ∀ k ∈ S, j≠k → a j + q ≤ a k ∨ a k + q ≤ a j)
    (hf : ∀ j ∈ S, f j ≤ 16/(a j:ℝ)^2) :
    ∑ j ∈ S, f j ≤ 32/(q:ℝ)^2 := by
  let r := fun j => a j / q
  have hi : Set.InjOn r S := by
    intro j hj k hk he
    by_contra hn
    have h1 := Nat.lt_div_mul_add (a:=a j) hq
    have h2 := Nat.lt_div_mul_add (a:=a k) hq
    have h3 := Nat.div_mul_le_self (a j) q
    have h4 := Nat.div_mul_le_self (a k) q
    unfold r at he;rw [he] at h1 h3
    rcases hs j hj k hk hn <;> omega
  have hr (j : ι) (hj : j ∈ S) : 1 ≤ r j :=
    (Nat.le_div_iff_mul_le hq).mpr (by simpa using (ha j hj).1)
  have hsub : S.image r ⊆ Ico 1 (M+1) := by
    intro n hn;obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_Ico.mpr ⟨hr j hj,Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (ha j hj).2)⟩
  let w := fun k : ℕ => 1/(k:ℝ) - 1/((k+1:ℕ):ℝ)
  have he (j : ι) (hj : j ∈ S) : f j ≤ 32/(q:ℝ)^2*w (r j) := by
    have hp : 0<r j := hr j hj
    have h1 : (r j:ℝ)*q ≤ a j := by exact_mod_cast (Nat.div_mul_le_self (a j) q)
    have h2 : 1 ≤ (r j:ℝ) := by exact_mod_cast hr j hj
    apply (hf j hj).trans
    apply le_trans (div_le_div_of_nonneg_left (by norm_num)
      (show 0<((r j:ℝ)*q)^2 by positivity) (pow_le_pow_left₀ (by positivity) h1 2))
    unfold w;push_cast;field_simp;linarith
  apply (sum_le_sum he).trans
  rw [← mul_sum,← sum_image hi]
  apply mul_le_of_le_one_right (by positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (by
    intro j hj _
    have h : 0<j := (mem_Ico.mp hj).1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast;linarith))))
  have h1 := sum_Ico_sub (fun k : ℕ => (1:ℝ)/k) (by omega : 1≤M+1)
  unfold w
  rw [sum_sub_distrib] at h1 ⊢
  rw [Nat.cast_one,div_one] at h1
  linarith only [h1,show 0 ≤ 1/((M+1:ℕ):ℝ) by positivity]

theorem interaction_row (G : Blocks ι M) (hq : 8 ≤ q)
    (hs : ∀ i j, i ≠ j → G.pos i+q ≤ G.pos j ∨ G.pos j+q ≤ G.pos i)
    (hu : ∀ i, 2*(G.pos i+1) ≤ M) (i : ι) :
    ∑ j, 2*coupling G (i,j) ≤ 64/(q:ℝ)^2 := by
  let S := univ.filter fun j => G.pos i < G.pos j
  let T := univ.filter fun j => G.pos j < G.pos i
  let f := fun j => 2*coupling G (i,j)
  have he : ∑ j, f j = ∑ j ∈ S, f j + ∑ j ∈ T, f j := by
    unfold S T;rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl;intro j _
    rcases lt_trichotomy (G.pos i) (G.pos j) with h|h|h
    · simp [h,not_lt.mpr h.le]
    · have := pos_one G h;subst j;simp [f,coupling]
    · simp [h,not_lt.mpr h.le]
  have h1 (j) (hj : j ∈ S) : G.pos i+q ≤ G.pos j := by
    have h := (mem_filter.mp hj).2
    rcases hs i j (by intro e;rw [e] at h;omega) <;> omega
  have h2 (j) (hj : j ∈ T) : G.pos j+q ≤ G.pos i := by
    have h := (mem_filter.mp hj).2
    rcases hs i j (by intro e;rw [e] at h;omega) <;> omega
  have hx : ∑ j ∈ S, f j ≤ 32/(q:ℝ)^2 := by
    apply spaced_sum (M:=M) f (fun j => G.pos j-G.pos i) (by omega)
    · intro j hj;have := h1 j hj;have := hu j;omega
    · intro j hj k hk hn;have := h1 j hj;have := h1 k hk;rcases hs j k hn <;> omega
    · intro j hj
      have h := h1 j hj
      have hn : i≠j := by intro he;rw [he] at h;omega
      unfold f;rw [coupling,ite_eq_right hn]
      exact (bond_decay G (i:=i) (by omega) (hu j)).2
  have hy : ∑ j ∈ T, f j ≤ 32/(q:ℝ)^2 := by
    apply spaced_sum (M:=M) f (fun j => G.pos i-G.pos j) (by omega)
    · intro j hj;have := h2 j hj;have := hu i;omega
    · intro j hj k hk hn;have := h2 j hj;have := h2 k hk;rcases hs j k hn <;> omega
    · intro j hj
      have h := h2 j hj
      have hn : j≠i := by intro he;rw [he] at h;omega
      unfold f;rw [c_symm,coupling,ite_eq_right hn]
      exact (bond_decay G (i:=j) (by omega) (hu i)).2
  exact he.le.trans ((add_le_add hx hy).trans (le_of_eq (by ring)))

end Mimics.Cuts
