module

public import Mimics.ResidueSharp

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D I S W : Finset ℤ} {Y E : Multiset ℤ} {U : ℤ → ℝ} {j : ℤ}


theorem cost_nn (S : Finset ℤ) (Y : Multiset ℤ) : 0 ≤ cost S Y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem res_vanish (hj : j ∈ Y) (S : Finset ℤ) : res S Y j = 0 := by
  rw [res,poly_hit hj,zero_div]

theorem cost_self (S : Finset ℤ) : cost S S.val = 0 := by
  exact sum_eq_zero fun i hi => by rw [res_vanish (Y:=S.val) hi];norm_num

theorem cancel_cost (hd : Disjoint I D) (E : Multiset ℤ) :
    cost (I ∪ D) (I.val + E) = cost D E := by
  unfold cost
  rw [sum_union hd,sum_eq_zero (s:=I),zero_add]
  · apply sum_congr rfl
    intro j hj
    have hn := disjoint_left.mp hd
    have hji : j ∉ I := fun hi => hn hi hj
    have hq : poly I.val j ≠ 0 := poly_nz fun _ hi => sub_ne_zero.mp (apart hji hi)
    have hu : (I ∪ D).erase j = I ∪ D.erase j := by
      ext i
      simp only [mem_union,mem_erase]
      by_cases h : i=j
      · subst i;simp [hji]
      · simp [h]
    have he : poly (I.val + E) j = poly I.val j * poly E j := by simp [poly]
    have hf : poly (I ∪ D.erase j).val j = poly I.val j * poly (D.erase j).val j := by
      simp only [poly_fin,prod_union (hd.mono_right (erase_subset j D))]
    rw [res,res,denom,denom,hu,he,hf,mul_div_mul_left _ _ hq]
  · intro j hj
    rw [res_vanish (show j ∈ I.val + E from Multiset.mem_add.mpr (.inl hj))]
    norm_num

theorem cancel_decomposition (h : Y.card = S.card) :
    ∃ (I D : Finset ℤ) (E : Multiset ℤ), S=I ∪ D ∧ Disjoint I D ∧ Y=I.val+E ∧
      E.card = D.card ∧ ∀ i ∈ E, i ∉ D := by
  let I := S.filter fun j => j ∈ Y
  have hi : I ⊆ S := filter_subset _ _
  have ht : I.val ≤ Y :=
    (Multiset.le_iff_subset I.nodup).mpr fun _ hj => (mem_filter.mp hj).2
  obtain ⟨E,hE⟩ := Multiset.le_iff_exists_add.mp ht
  refine ⟨I,S \ I,E,(union_sdiff_of_subset hi).symm,disjoint_sdiff,hE,?_,?_⟩
  · rw [card_sdiff_of_subset hi,←h,hE,Multiset.card_add,card_val]
    omega
  · intro j hj hd
    have hh : j ∈ Y := hE.symm ▸ Multiset.mem_add.mpr (.inr hj)
    exact (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,hh⟩)

theorem wrong_cost (h : Y.card = S.card) (hne : Y ≠ S.val) : 1/2 ≤ cost S Y := by
  obtain ⟨I,D,E,rfl,hd,rfl,hc,he⟩ := cancel_decomposition h
  have ht : D.Nonempty := by
    by_contra! hz
    have hx := Multiset.card_eq_zero.mp (hc.trans (by simp [hz]))
    exact hne (by simp [hz,hx])
  rw [cancel_cost hd]
  exact (lemma_6_3 D E ht hc he).1

end Mimics.Pattern
