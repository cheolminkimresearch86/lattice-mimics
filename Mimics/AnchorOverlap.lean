module

public import Mimics.AnchorBorder
public import Mimics.AnchorBandwidth
public import Mimics.AnchorHits

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} {a : ℝ} {P : Measure Counts}

theorem minor_zero {T : Finset ℤ} {z : Sites r}
    (hne : ¬Function.Injective (atNode (T:=T) z)) : minorAt a T z = 0 := by
  unfold Function.Injective at hne
  push Not at hne
  obtain ⟨i,j,hij,hne⟩ := hne
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [Arc.block,hij]

def missed (S : Finset ℤ) (z : Sites r) : Finset ℤ := by
  classical
  exact S.filter (fun j => j ∉ Set.range z)

theorem missed_mem {S : Finset ℤ} {z : Sites r} {j : ℤ} :
    j ∈ missed S z ↔ j ∈ S ∧ j ∉ Set.range z := by
  classical
  exact mem_filter

theorem overlap_main (hp : Sampled a P) (S : Finset ℤ) {z : Sites r}
    (hz : Function.Injective z) :
    P.real (active z ∩ Binary.occupied S) =
      minorAt a (missed S z) z * ∏ i ∈ S \ missed S z, hit i z := by
  classical
  have hi : Function.Injective (atNode (T:=missed S z) z) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hz he)
    · exact ((missed_mem.mp j.property).2 ⟨i,he⟩).elim
    · exact ((missed_mem.mp i.property).2 ⟨j,he.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have he : active z ∩ Binary.occupied S =
      {N : Counts | ∀ i, N (atNode (T:=missed S z) z i) = 1} := by
    ext N
    constructor
    · rintro ⟨⟨_,hn⟩,hs⟩ (i|i)
      · exact hn i
      · exact hs i.val (missed_mem.mp i.property).1
    · intro hn
      refine ⟨⟨hz,fun i => hn (Sum.inl i)⟩,?_⟩
      intro i hi
      by_cases hu : i ∈ Set.range z
      · obtain ⟨j,rfl⟩ := hu
        exact hn (Sum.inl j)
      exact hn (Sum.inr ⟨i,missed_mem.mpr ⟨hi,hu⟩⟩)
  have hh (i) (hi : i ∈ S \ missed S z) : hit i z = 1 := by
    have h := mem_sdiff.mp hi
    rw [hit_value i hz,ite_eq_left (by by_contra hn;exact h.2 (missed_mem.mpr ⟨h.1,hn⟩))]
  rw [he,mass_any hp _ hi,prod_eq_one hh,mul_one]
  rfl

theorem overlap_identity (hp : Sampled a P) (S : Finset ℤ) (z : Sites r) :
    P.real (active z ∩ Binary.occupied S) =
    ∑ T ∈ S.powerset, minorAt a T z * ∏ i ∈ S \ T, hit i z := by
  classical
  by_cases hz : Function.Injective z
  · rw [sum_eq_single (missed S z)]
    · exact overlap_main hp S hz
    · intro T hT hne
      by_cases hm : T ⊆ missed S z
      · obtain ⟨i,hi,hn⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hm,hne⟩)
        rw [prod_eq_zero (mem_sdiff.mpr ⟨(missed_mem.mp hi).1,hn⟩)
          ((hit_value i hz).trans (ite_eq_right (missed_mem.mp hi).2)),mul_zero]
      · obtain ⟨i,hi,hn⟩ := Set.not_subset.mp (show ¬(T:Set ℤ) ⊆ missed S z from hm)
        have hr : i ∈ Set.range z := by
          by_contra hn'
          exact hn (missed_mem.mpr ⟨mem_powerset.mp hT hi,hn'⟩)
        obtain ⟨k,hk⟩ := hr
        apply mul_eq_zero_of_left
        apply minor_zero
        intro hi'
        exact Sum.inl_ne_inr (hi' (a₁:=Sum.inl k) (a₂:=Sum.inr ⟨i,hi⟩) hk)
    · intro hn
      exact (hn (mem_powerset.mpr fun _ hi => (missed_mem.mp hi).1)).elim
  · rw [show active z = ∅ by ext N; simp [active,hz],Set.empty_inter,measureReal_empty]
    symm
    refine sum_eq_zero fun T _ => mul_eq_zero_of_left (minor_zero ?_) _
    exact fun hi => hz (fun _ _ he => Sum.inl.inj (hi (congrArg id he :
      atNode (T:=T) z (Sum.inl _) = atNode z (Sum.inl _))))

end Mimics.Coupling
