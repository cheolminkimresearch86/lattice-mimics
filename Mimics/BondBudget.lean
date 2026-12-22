module

public import Mimics.NeighborOdds

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} (G : Blocks ι M)

omit [Fintype ι] [DecidableEq ι] in
theorem pos_one : Function.Injective G.pos := by
  intro i j h
  by_contra hn
  have := G.sep i j hn;omega

omit [Fintype ι] [DecidableEq ι] in
theorem c_symm (i j : ι) : coupling G (i,j) = coupling G (j,i) := by
  by_cases h : i=j
  · rw [h]
  simp [coupling,h,Ne.symm h,mixed_sym G i j]

omit [DecidableEq ι] in
theorem row_sum (h : Sparse G) (i : ι) : ∑ j, coupling G (i,j) ≤ 2/255 := by
  classical
  let S := univ.filter (fun j => G.pos i < G.pos j)
  let T := univ.filter (fun j => G.pos j < G.pos i)
  have hs (j) (hj : j ∈ S) : G.pos i+256 ≤ G.pos j := by
    have he := (mem_filter.mp hj).2
    have := h.1 i j (by intro e;rw [e] at he;omega);omega
  have ht (j) (hj : j ∈ T) : G.pos j+256 ≤ G.pos i := by
    have he := (mem_filter.mp hj).2
    have := h.1 i j (by intro e;rw [e] at he;omega);omega
  have h1 := side_bill G i S (fun j => G.pos j-G.pos i)
    (fun j hj k hk e => pos_one G (by have := hs j hj;have := hs k hk;dsimp at e;omega))
    (fun j hj => by have := hs j hj;have := h.2 j;omega)
    (fun j hj => by
      have := hs j hj
      rw [coupling,ite_eq_right (show i≠j by intro e;rw [e] at this;omega),mixed_dist _ _ _ (by dsimp; omega)])
  have h2 := side_bill G i T (fun j => G.pos i-G.pos j)
    (fun j hj k hk e => pos_one G (by have := ht j hj;have := ht k hk;dsimp at e;omega))
    (fun j hj => by have := ht j hj;have := h.2 i;omega)
    (fun j hj => by
      have := ht j hj
      rw [c_symm,coupling,ite_eq_right (show j≠i by intro e;rw [e] at this;omega),mixed_dist _ _ _ (by dsimp; omega)])
  have he : ∑ j, coupling G (i,j) = ∑ j ∈ S, coupling G (i,j) + ∑ j ∈ T, coupling G (i,j) := by
    unfold S T;rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (G.pos i) (G.pos j) with he|he|he
    · simp [he,not_lt.mpr he.le]
    · rw [pos_one G he];simp [coupling]
    · simp [he,not_lt.mpr he.le]
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem bond_le (x : ι → Bool) (e : Edges ι) :
    bonds (bondRate G) x e ≤ coupling G e := by
  have ha := interaction G e
  have hb : 0 ≤ coupling G e := one_le_exp_iff.mp (sub_nonneg.mp ha)
  unfold bonds
  split
  · rw [bondRate,show 1+(exp (coupling G e)-1) = exp (coupling G e) by ring,
      sub_div,div_self (exp_pos _).ne',one_div,← exp_neg]
    linarith [add_one_le_exp (-coupling G e)]
  · exact hb

def meets (S : Finset ι) (e : Edges ι) : Prop := e.1 ∈ S ∨ e.2 ∈ S
def fee (S : Finset ι) (y : Bonds ι) := ∑ e, if meets S e then bit (y e) else 0
theorem bond_mean (h : Sparse G) (S : Finset ι) (x : ι → Bool) :
    ∑ e, (if meets S e then bonds (bondRate G) x e else 0) ≤ S.card * (4/255:ℝ) := by
  let f (i j : ι) := if i ∈ S then coupling G (i,j) else 0
  have he : ∑ i, ∑ j, f i j ≤ S.card * (2/255:ℝ) := by
    simp only [f,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    simpa using sum_le_sum (s:=S) fun i _ => row_sum G h i
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hc := bond_le G x (i,j)
      have hn := (bonds_prob (interaction G) x (i,j)).1
      unfold f;rw [c_symm G j i]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [meets,hi,hj] <;> linarith
    _ ≤ _ := by simp only [sum_add_distrib];rw [sum_comm (f:=fun i j => f j i)];linarith

end Mimics.Cuts
