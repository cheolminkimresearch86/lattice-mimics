module

public import Mimics.PrefixTail

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}

def strip (R m : ℕ) (S : Finset ℤ) :=
  univ.filter fun j : Fin m => (j.val:ℤ) - R ∈ S

def subword (R m : ℕ) (X : Counts) :=
  univ.filter fun j : Fin m => X ((j.val:ℤ)-R) = 1

theorem read_strip (R : ℕ) (hm : m ≤ M) (S : Finset ℤ) :
    arc (strip R M S) 0 m = Parity.read m (strip R m S) := by
  simp only [arc,Parity.read,word,Nat.zero_add]
  rw [show (fun x : ℕ => x) = id from rfl,List.map_id]
  congr 1
  apply List.filter_congr
  intro i hi
  have hl := List.mem_range.mp hi
  rw [hit_lt _ (hl.trans_le hm),dite_eq_left hl]
  apply Bool.eq_iff_iff.mpr
  simp [strip]

theorem read_subword (R m : ℕ) (X : Counts) :
    Parity.read m (subword R m X) = configWord (shift (-(R:ℤ)) X) m := by
  unfold Parity.read configWord word
  congr 1
  apply List.filter_congr
  intro i hi
  rw [dite_eq_left (List.mem_range.mp hi)]
  apply Bool.eq_iff_iff.mpr
  simp [subword,bits,shift,sub_eq_add_neg]
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

structure Core (X : Counts) (n : ℕ) (S : Finset ℤ) : Prop where
  sub : ∀ i ∈ S, X i = 1
  full : ∀ i ∈ win n, X i = 1 → i ∈ S

theorem prefix_cost (h : Core X n S) (hm : m ≤ 2*R) (hn : n ≤ R) :
    |(line (arc (strip R (2*R) S) 0 m):ℝ) - score m (shift (-(R:ℤ)) X)| ≤
      4 * ((R:ℝ) - n) := by
  have hu : strip R m S ⊆ subword R m X :=
    fun j hj => mem_filter.mpr ⟨mem_univ _,h.sub _ (mem_filter.mp hj).2⟩
  have hl : (subword R m X \ strip R m S).card ≤ (win R \ win n).card := by
    refine card_le_card_of_injOn (fun j : Fin m => (j.val:ℤ)-R) ?_ ?_
    · intro j hj
      obtain ⟨he,ht⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨mem_win.mpr (by dsimp;omega),fun hx =>
        ht (mem_filter.mpr ⟨mem_univ _,h.full _ hx (mem_filter.mp he).2⟩)⟩
    · intro i _ j _ h
      exact Fin.ext (by dsimp at h;omega)
  rw [card_sdiff_of_subset hu,card_sdiff_of_subset (win_mono hn),card_win,card_win] at hl
  obtain ⟨h1,h2⟩ := sublist_line (read_mono hu)
  rw [Quad.read_length,Quad.read_length] at h2
  rw [read_strip R hm,score,←read_subword,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h1))]
  have ht : line (Parity.read m (subword R m X)) + 4*n ≤
      line (Parity.read m (strip R m S)) + 4*R := by omega
  have ht' : (line (Parity.read m (subword R m X)):ℝ) + 4*n ≤
      line (Parity.read m (strip R m S)) + 4*R := by exact_mod_cast ht
  linarith

def Regular (M : ℕ) (s : ℕ → ℕ) (b E : ℝ) :=
  ∀ m ≤ M, |(∑ j ∈ range m, ((s j:ℝ)-b))| ≤ E

theorem edge_error (T : Finset (Fin M)) (m : ℕ) :
    |(∑ j ∈ range m, (1-(mult T j:ℝ))) - line (arc T 0 m)| ≤ 1 := by
  have h := (lemma_4_3 T 0 m).1
  simp only [zero_add] at h
  exact_mod_cast h

theorem prefix_regular (h : Core X n S) (hn : n ≤ R)
    (hu : 0 < u) (hg : X ∉ noise P R (2*R) u) :
    Regular (2*R) (mult (strip R (2*R) S)) (1-rho P)
      (u+2+4*((R:ℝ)-n)) := by
  intro m hm
  have hh := prefix_cost h hm hn
  have he := edge_error (strip R (2*R) S) m
  have hx : |score m (shift (-(R:ℤ)) X) - m*rho P| ≤ u+1 := by
    cases m with
    | zero => simp [score,configWord,word,line,steps_nil,edge];linarith
    | succ i => exact le_of_not_gt fun h => hg (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hm,h⟩)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,abs_le] at he ⊢
  rw [abs_le] at hh hx
  constructor <;> linarith

end Mimics.Pattern
