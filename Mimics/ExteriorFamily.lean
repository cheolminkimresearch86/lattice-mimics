module

public import Mimics.ExteriorCharge

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}


theorem charge_forced (hs : Separator W g S U) (h : loss S U V.val ≠ 0) :
    V.card = S.card ∧ V ∩ W ⊆ S ∧ (V \ W).Nonempty := by
  have hc : V.card = S.card := by
    by_contra hn
    exact h (by simp [loss,bonus,marked,hn])
  have hi : V ∩ W ⊆ S := by
    intro i hI
    obtain ⟨hi,hw⟩ := mem_inter.mp hI
    by_contra hn
    have hz : (V.val.map U).prod = 0 := prod_eq_zero hi (hs.vanish i hw hn)
    exact h (by simp [loss,bonus,marked,hz])
  refine ⟨hc,hi,?_⟩
  by_contra! he
  have hv : V ⊆ W := sdiff_eq_empty_iff_subset.mp he
  rw [inter_eq_left.mpr hv] at hi
  have hvs := eq_of_subset_of_card_le hi hc.ge
  exact h (by rw [hvs,loss,cost_self,mul_zero,mul_zero])

theorem charge_count (hc : ∀ S ∈ A, V.card = S.card ∧ V ∩ W ⊆ S ∧ S ⊆ W) :
    A.card ≤ W.card ^ (V \ W).card := by
  let I := V ∩ W
  have he : V \ W = V \ I := by ext i;simp [I]
  apply le_trans _ (Nat.choose_le_pow W.card (V \ W).card)
  rw [←card_powersetCard]
  apply card_le_card_of_injOn (fun S => S \ I)
  · intro S h
    obtain ⟨hh,hi,hw⟩ := hc S h
    apply mem_powersetCard.mpr
    rw [card_sdiff_of_subset hi,he,card_sdiff_of_subset (inter_subset_left : I ⊆ V),hh]
    exact ⟨(sdiff_subset).trans hw,rfl⟩
  · intro S h T t he'
    change S \ I = T \ I at he'
    exact (union_sdiff_of_subset (hc S h).2.1).symm.trans
      ((congrArg (fun D => I ∪ D) he').trans (union_sdiff_of_subset (hc T t).2.1))

theorem charge_set (hs : Separator W g S U) (hg : ∀ i, 0 ≤ g i)
    (h : loss S U V.val ≠ 0) :
    loss S U V.val ≤ 2 * W.card * ∏ e ∈ V \ W, g e := by
  obtain ⟨hc,hi,_⟩ := charge_forced hs h
  let I := V ∩ W
  have hv : I ∪ (V \ W) = V := by ext i;simp [I]
  have hh : (V \ W).card = (S \ I).card := by
    rw [card_sdiff_of_subset hi]
    have ht := card_union_of_disjoint (disjoint_sdiff_inter V W).symm
    rw [show V ∩ W ∪ (V \ W) = V from hv,hc] at ht
    omega
  have hs' : Separator W g (I ∪ (S \ I)) U := by rwa [union_sdiff_of_subset hi]
  have h' := charge hs' hg disjoint_sdiff (disjoint_sdiff_inter V W).symm
    (fun _ he => (mem_sdiff.mp he).2) hh
  rw [union_sdiff_of_subset hi,hv] at h'
  exact h'

theorem family_charge (hs : ∀ S ∈ A, Separator W g S (u S))
    (hg : ∀ i, 0 ≤ g i) (V : Finset ℤ) :
    ∑ S ∈ A, loss S (u S) V.val ≤
      2 * W.card * ((∏ i ∈ V, (1 + W.card * g i)) - 1) := by
  let R := A.filter fun S => loss S (u S) V.val ≠ 0
  let t (T : Finset ℤ) := ∏ e ∈ T, (W.card:ℝ) * g e
  have ht (T : Finset ℤ) : 0 ≤ t T :=
    prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hg i)
  have htot : (∏ i ∈ V, (1 + W.card * g i)) - 1 =
      ∑ T ∈ V.powerset.erase ∅, t T := by
    rw [prod_one_add,eq_comm,eq_sub_iff_add_eq]
    simp [t]
  rw [htot,←sum_subset (show R ⊆ A from filter_subset _ _) (by
    intro S ha hr
    exact not_ne_iff.mp (fun h => hr (mem_filter.mpr ⟨ha,h⟩)))]
  by_cases hr : R.Nonempty
  · have hx (S) (h : S ∈ R) := charge_forced (hs S (mem_filter.mp h).1) (mem_filter.mp h).2
    have hc := charge_count (A:=R) (fun S h =>
      ⟨(hx S h).1,(hx S h).2.1,(hs S (mem_filter.mp h).1).sub⟩)
    obtain ⟨S,hS⟩ := hr
    have hm : V \ W ∈ V.powerset.erase ∅ :=
      mem_erase.mpr ⟨(hx S hS).2.2.ne_empty,mem_powerset.mpr sdiff_subset⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (single_le_sum (f:=t) (fun T _ => ht T) hm) (by positivity))
    apply (sum_le_sum (fun S h => charge_set (hs S (mem_filter.mp h).1) hg
      (mem_filter.mp h).2)).trans
    rw [sum_const,nsmul_eq_mul]
    unfold t
    rw [prod_mul_distrib,prod_const,mul_left_comm]
    have h' : (R.card:ℝ) ≤ (W.card:ℝ) ^ (V \ W).card := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h'
      (prod_nonneg fun i _ => hg i)) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hr,sum_empty]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ht _)

end Mimics.Pattern
