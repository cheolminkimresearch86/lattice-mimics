module

public import Mimics.SevenRows

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} (G : Blocks ι M)

omit [DecidableEq ι] in
theorem row_sum (h : Sparse G) (i : ι) : ∑ j, |coupling G (i,j)| ≤ 4/252 := by
  classical
  let S := univ.filter (fun j => G.pos i < G.pos j)
  let T := univ.filter (fun j => G.pos j < G.pos i)
  have hs (j) (hj : j ∈ S) : G.pos i+256 ≤ G.pos j := by
    have he := (mem_filter.mp hj).2
    have := h.1 i j (by intro e;rw [e] at he;omega);omega
  have ht (j) (hj : j ∈ T) : G.pos j+256 ≤ G.pos i := by
    have he := (mem_filter.mp hj).2
    have := h.1 i j (by intro e;rw [e] at he;omega);omega
  have h1 := side G h i S (fun j => G.pos j-G.pos i)
    (fun j hj => .inl ⟨hs j hj,rfl⟩)
    (fun j k hj hk e => by have := hs j hj;have := hs k hk;have := h.1 j k e;omega)
  have h2 := side G h i T (fun j => G.pos i-G.pos j)
    (fun j hj => .inr ⟨ht j hj,rfl⟩)
    (fun j k hj hk e => by have := ht j hj;have := ht k hk;have := h.1 j k e;omega)
  have he : ∑ j, |coupling G (i,j)| = ∑ j ∈ S, |coupling G (i,j)| + ∑ j ∈ T, |coupling G (i,j)| := by
    unfold S T;rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (G.pos i) (G.pos j) with he|he|he
    · simp [he,not_lt.mpr he.le]
    · rw [show i=j by by_contra hn;have := G.sep i j hn;omega];simp [coupling]
    · simp [he,not_lt.mpr he.le]
  linarith

theorem bond_mean (h : Sparse G) (S : Finset ι) (x : ι → Bool) :
    ∑ e, (if meets S e then tag (coupling G) x e else 0) ≤ S.card * (8/252:ℝ) := by
  let f (i j : ι) := if i ∈ S then |coupling G (i,j)| else 0
  have he : ∑ i, ∑ j, f i j ≤ S.card * (4/252:ℝ) := by
    simp only [f,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    simpa using sum_le_sum (s:=S) fun i _ => row_sum G h i
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hc := tag_small (J:=coupling G) x (i,j)
      have hn := (tag_prob (coupling G) x (i,j)).1
      unfold f;rw [c_symm G j i]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [meets,hi,hj] <;> linarith
    _ ≤ _ := by simp only [sum_add_distrib];rw [sum_comm (f:=fun i j => f j i)];linarith

theorem fees (h : Sparse G) (S : Finset ι) (x : ι → Bool) :
    Pr (trials (tag (coupling G) x)) (fun y => (S.card:ℝ)/4 ≤ fee S y) ≤
      exp (-(S.card:ℝ)/8) := by
  let q := fun (e : Edges ι) (b : Bool) => if meets S e then bit b else 0
  have hq : ∀ e b, q e b = 0 ∨ q e b = 1 := by
    intro e b; unfold q bit; split_ifs <;> simp
  have he (e : Edges ι) :
      E (coin (tag (coupling G) x e)) (q e) =
        if meets S e then tag (coupling G) x e else 0 := by
    by_cases hh : meets S e <;> simp [q,E,coin,bit,hh]
  refine (exp_count (tag_prob (coupling G) x) hq _).trans (exp_le_exp.mpr ?_)
  simp_rw [he]
  linarith [bond_mean G h S x,Nat.cast_nonneg (α:=ℝ) S.card]

end Mimics.Seven
