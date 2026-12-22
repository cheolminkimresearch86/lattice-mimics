module

public import Mimics.AnchorBorder

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts}
def triple : Finset ℤ := {0,1,2}
abbrev Piece := ↥triple.powerset

def first (a : ℝ) : Option ℤ → ℝ
  | none => 1
  | some _ => a

def pair (a : ℝ) (u v : ℤ) : Option ℤ → ℝ
  | none => 0
  | some i => (defect a i u v + defect a i v u)/2

def moment (P : Measure Counts) (S : Piece) : Option ℤ → ℝ
  | none => P.real (Binary.occupied S.val)
  | some i => P.real (Binary.occupied (insert i S.val))

theorem symmetrize (a : ℝ) (S : Finset ℤ) (i : ℤ) :
    (∑ k : S, ∑ j : S, (mat a S)⁻¹ j k * pair a j k (some i)) = adjust a S i := by
  have hs : ((mat a S)⁻¹).IsHermitian := (Arc.hermitian _ _).inv
  have hh (j k : S) : (mat a S)⁻¹ j k = (mat a S)⁻¹ k j := hs.apply k j
  have ht : (∑ k : S, ∑ j : S, (mat a S)⁻¹ j k * defect a i k j) = adjust a S i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hh]
  simp only [pair,←mul_div_assoc,mul_add,←sum_div,sum_add_distrib]
  rw [ht,←adjust]
  ring

theorem moment_eq (ha : 0 < a) (h : Sampled a P) (S : Piece) :
    moment P S = (mat a S.val).det • (first a -
      ∑ k : S.val, ∑ j : S.val, (mat a S.val)⁻¹ j k • pair a j k) := by
  funext x
  simp only [Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
  cases x with
  | none =>
    simp only [moment,first,pair,mul_zero,sum_const_zero,sub_zero,mul_one]
    exact h.2.2 S.val
  | some i =>
    rw [symmetrize]
    exact anchor_site ha h S.val i

def pairs3 : Finset (ℤ × ℤ) := (triple ×ˢ triple).filter fun p => p.1 ≤ p.2

open Submodule
def generators (a : ℝ) : Finset (Option ℤ → ℝ) := by
  classical
  exact insert (first a) (pairs3.image fun p => pair a p.1 p.2)

theorem pair_mem (a : ℝ) {u v : ℤ} (hu : u ∈ triple) (hv : v ∈ triple) :
    pair a u v ∈ span ℝ (generators a : Set (Option ℤ → ℝ)) := by
  classical
  apply subset_span
  apply mem_insert_of_mem
  rcases le_total u v with h|h
  · exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,h⟩,rfl⟩
  · exact mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,h⟩,by
      funext x
      cases x <;> simp [pair,add_comm]⟩

theorem annihilator (ha : 0 < a) (h : Sampled a P) :
    ∃ c : Piece → ℝ, (∑ S, c S • moment P S) = 0 ∧ ∃ S, c S ≠ 0 := by
  classical
  let V := span ℝ (generators a : Set (Option ℤ → ℝ))
  have hm (S : Piece) : moment P S ∈ V := by
    have hu := mem_powerset.mp S.property
    rw [moment_eq ha h]
    refine V.smul_mem _ (V.sub_mem (subset_span (mem_insert_self _ _)) ?_)
    exact V.sum_mem fun k _ => V.sum_mem fun j _ => V.smul_mem _
      (pair_mem a (hu j.property) (hu k.property))
  let f (S : Piece) : V := ⟨moment P S,hm S⟩
  have hd : Module.finrank ℝ V ≤ 7 := by
    refine (finrank_span_finset_le_card (R:=ℝ) (generators a)).trans ?_
    unfold generators
    have ht : pairs3.card = 6 := by decide
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ht.le) _)
  have hnot : ¬ LinearIndependent ℝ f := by
    intro hi
    have he : Fintype.card Piece = 8 := by rw [Fintype.card_coe,card_powerset]; decide
    have hh := hi.fintype_card_le_finrank
    omega
  obtain ⟨c,hc,hne⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨c,?_,hne⟩
  simpa only [map_sum,map_smul,map_zero] using! congrArg V.subtype hc

end Mimics.Coupling
