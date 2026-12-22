module

public import Mimics.QuadReserve
public import Mimics.ArcHalf
public import Mimics.ThinBound

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


def seg (hm : 0 < M) (a n : ℕ) (i : Fin n) := residue hm ((i.val:ℤ) + a)
def slab (hm : 0 < M) (a n : ℕ) (T : Finset (Fin M)) := restrictBits (seg hm a n) T

theorem seg_inj (hm : 0 < M) (a : ℕ) (hn : n ≤ M) : Function.Injective (seg hm a n) := by
  intro i j h
  have he : |((i.val:ℤ) + a : ℤ) - ((j.val:ℤ) + a)| < (M:ℤ) := by rw [abs_lt];omega
  exact Fin.ext (by have ht := residue_inj hm (by exact_mod_cast he :
    |(((i.val:ℤ)+a:ℤ):ℝ) - (((j.val:ℤ)+a:ℤ):ℝ)| < M) h;omega)

theorem hit_residue (hm : 0 < M) (T : Finset (Fin M)) (i : ℕ) :
    hit T i = decide (residue hm i ∈ T) := by
  have he : (⟨i%M,Nat.mod_lt _ hm⟩ : Fin M) = residue hm i := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [residue_val]
    simp
  simp [hit, Nat.mod_lt _ hm,he]

theorem slab_hit (hm : 0 < M) (T : Finset (Fin M)) (a n : ℕ) (i : Fin n) :
    hit T (a + i.val) = decide (i ∈ slab hm a n T) := by
  simp [hit_residue hm,slab,restrictBits,seg,add_comm]

theorem word_slab (hm : 0 < M) (T : Finset (Fin M)) (a n : ℕ) :
    word n (fun j => hit T (a+j)) = Parity.read n (slab hm a n T) := by
  unfold Parity.read word
  congr 1
  apply List.filter_congr
  intro i hi
  have h := List.mem_range.mp hi
  rw [dite_eq_left h]
  exact slab_hit hm T a n ⟨i,h⟩

theorem color_add (a i : ℕ) : color (a+i) = if color a then !color i else color i := by
  induction a with
  | zero => simp [color]
  | succ a ih =>
    rw [Nat.succ_add,color_succ,ih,color_succ]
    cases color a <;> simp

theorem arc_line (hm : 0 < M) (T : Finset (Fin M)) (a n : ℕ) :
    line (arc T a n) = line (Parity.read n (slab hm a n T)) := by
  rw [← word_slab,arc,List.filter_map,List.map_map,word]
  have h : color ∘ (a+·) = if color a then Bool.not ∘ color else color := by
    funext i
    simp only [Function.comp_apply,color_add]
    split <;> rfl
  rw [h]
  split
  · rw [← List.map_map,flip_line]; rfl
  · rfl

theorem read_length (T : Finset (Fin n)) : (Parity.read n T).length = T.card := by
  let f := fun i : ℕ => if h : i < n then decide (⟨i,h⟩ ∈ T) else false
  have he : ((List.range n).filter f).toFinset = T.image Fin.val := by
    ext i
    by_cases h : i < n
    · simp only [List.mem_toFinset,List.mem_filter,List.mem_range,h,true_and,f,dite_eq_left,
        decide_eq_true_eq,mem_image]
      exact ⟨fun hi => ⟨⟨i,h⟩,hi,rfl⟩,fun ⟨j,hj,e⟩ => (Fin.ext e : j = ⟨i,h⟩) ▸ hj⟩
    · simp [h,show ∀ j : Fin n, j.val ≠ i from fun j e => h (e ▸ j.isLt)]
  rw [Parity.read,word,List.length_map,← List.toFinset_card_of_nodup
    (List.nodup_range.filter f),he,card_image_of_injective _ Fin.val_injective]

def bit (T : Finset (Fin M)) (j : ℕ) := if hit T j then 1 else 0

theorem bit_count (hm : 0 < M) (T : Finset (Fin M)) (a n : ℕ) :
    tally (bit T) a n = (slab hm a n T).card := by
  rw [tally,← Fin.sum_univ_eq_sum_range (fun i => bit T (a+i)) n]
  simp [bit,slab_hit hm]

theorem bit_full (hm : 0 < M) (T : Finset (Fin M)) :
    tally (bit T) 0 M = T.card := by
  have he : slab hm 0 M T = T := by
    ext i
    have h := slab_hit hm T 0 M i
    rw [zero_add] at h
    rw [← hit_fin T i,h,decide_eq_true_eq]
  rw [bit_count hm,he]

end Mimics.Quad
