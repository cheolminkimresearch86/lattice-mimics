module
public import Revision.FourthSign
public import Mimics.SevenFees
public import Mimics.SignedTags
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1100000
variable {ι : Type} {M : ℕ}

theorem tail_formula {u : ℕ} (hu : 2 ≤ u) :
    tailStep M u = Sign.diff 3 (Sign.diff 1 (Sign.g0 (π/M))) ((u:ℝ)-2) := by
  have h (n : ℕ) : log (chordL M n) = Sign.g0 (π/M) n := by
    unfold chordL Cycle.angle Sign.g0
    rw [div_mul_eq_mul_div]
  simp only [tailStep,Cuts.diff,h,Sign.diff,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub hu,Nat.cast_ofNat]
  rw [show (u:ℝ)-2+3 = u+1 by ring]

theorem directed_difference (G : Blocks ι M) (i j : ι)
    (hs : G.pos i+256 ≤ G.pos j) :
    coupling G (i,j) =
      Sign.twice (Sign.g0 (π/M)) ((G.pos j:ℝ)-G.pos i-4) := by
  let f := Sign.diff 3 (Sign.diff 1 (Sign.g0 (π/M)))
  let x := (G.pos j:ℝ)-G.pos i-4
  have hh (l : ℕ) (h1 : 1 ≤ l) (h5 : l ≤ 5) :
      slope G i (atB G j l) = f (x+((l:ℝ)-1)) := by
    rw [after G i _ (by rw [at_val];omega),at_val,Nat.mod_eq_of_lt (by omega),tail_formula (by omega)]
    unfold f x
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
    congr 1
    ring
  rw [coupling,ite_eq_right (show i ≠ j by intro e;rw [e] at hs;omega),mixed,left,right,
    hh 1 (by decide) (by decide),hh 2 (by decide) (by decide),hh 5 (by decide) (by decide),
    hh 4 (by decide) (by decide)]
  change _ = (f (x+3+1)-f (x+3))-(f (x+1)-f x)
  push_cast;ring_nf

theorem directed_neg (G : Blocks ι M) (i j : ι) (hs : G.pos i+256 ≤ G.pos j) :
    coupling G (i,j) < 0 := by
  rw [directed_difference G i j hs]
  have hl : (G.pos i:ℝ)+256 ≤ G.pos j := by exact_mod_cast hs
  have hu : (G.pos j:ℝ)+6 < M := by exact_mod_cast G.room j
  exact Sign.sign (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) (G.pos i)])

def fullEdge (G : Blocks ι M) (i j : ι) := coupling G (i,j) + coupling G (j,i)
theorem edge_negative (G : Blocks ι M) (hs : Sparse G) {i j : ι} (hne : i ≠ j) :
    fullEdge G i j < 0 := by
  unfold fullEdge
  rcases hs.1 i j hne with h|h
  · rw [c_symm G j i];linarith [directed_neg G i j h]
  · rw [c_symm G i j];linarith [directed_neg G j i h]

theorem total_influence [Fintype ι] (G : Blocks ι M) (hs : Sparse G) (i : ι) :
    (∑ j, |fullEdge G i j|) ≤ 8/252 ∧ (8:ℝ)/252 < 1/24 := by
  refine ⟨?_,by norm_num⟩
  have he (j : ι) : |fullEdge G i j| = 2*|coupling G (i,j)| := by
    rw [fullEdge,c_symm G j i,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp_rw [he,←mul_sum]
  linarith [row_sum G hs i]

theorem no_tag_pair (G : Blocks ι M) (x : ι → Bool) (i j : ι) :
    (1-tag (coupling G) x (i,j)) * (1-tag (coupling G) x (j,i)) =
      exp (min 0 (fullEdge G i j)) /
      exp (if active x (i,j) then fullEdge G i j else 0) := by
  simp only [tag,sub_sub_cancel,active,Bool.and_comm (x j) (x i),fullEdge,c_symm G j i,
    ←exp_add,←exp_sub]
  congr 1
  rcases le_total 0 (coupling G (i,j)) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    by_cases ht : (x i && x j) = true <;> simp [ht]
  · rw [min_eq_right h,min_eq_right (by linarith)]
    by_cases ht : (x i && x j) = true <;> simp [ht]
end Mimics.Seven
