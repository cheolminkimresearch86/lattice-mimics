module

public import Mimics.MarkedIdentity

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}


structure Separator (W : Finset ℤ) (g : ℤ → ℝ) (S : Finset ℤ) (U : ℤ → ℝ) : Prop where
  sub : S ⊆ W
  nn : ∀ i, 0 ≤ U i
  pos : ∀ i ∈ S, 0 < U i
  vanish : ∀ i ∈ W, i ∉ S → U i = 0
  tail : ∀ e ∉ W, ∀ j ∈ W, ∀ i ∈ S, U e * ((j:ℝ)-e)^2 ≤ g e * U i

theorem prod_pair {f : ℤ → ℝ} (h : E.card = D.card)
    (hn : ∀ e ∈ E, 0 ≤ f e) (ht : ∀ e ∈ E, ∀ i ∈ D, f e ≤ g e * U i) :
    ∏ e ∈ E, f e ≤ (∏ e ∈ E, g e) * ∏ i ∈ D, U i := by
  let b : E ≃ D := Fintype.equivOfCardEq (by simpa using h)
  rw [prod_subtype E (fun _ => Iff.rfl) f,prod_subtype E (fun _ => Iff.rfl) g,
    prod_subtype D (fun _ => Iff.rfl) U,←b.prod_comp,←prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => hn _ i.property) (fun i _ => ht _ i.property _ (b i).property)

theorem denom_lower (D : Finset ℤ) (j : ℤ) : 1 ≤ denom D j ^ 2 := by
  rw [denom,poly_fin,←prod_pow]
  exact one_le_prod₀ fun i hi => distance_sq (mem_erase.mp hi).1.symm

theorem exterior_res (hs : Separator W g S U) (hd : D ⊆ S) (he : ∀ e ∈ E, e ∉ W)
    (h : E.card = D.card) (j : ℤ) (hj : j ∈ D) :
    ((∏ e ∈ E, U e) / ∏ i ∈ D, U i) * res D E.val j ^ 2 ≤ ∏ e ∈ E, g e := by
  have hp : 0 < ∏ i ∈ D, U i := prod_pos fun i hi => hs.pos i (hd hi)
  have hr : res D E.val j ^ 2 ≤ poly E.val j ^ 2 := by
    rw [res,div_pow]
    exact div_le_self (sq_nonneg _) (denom_lower D j)
  apply (mul_le_mul_of_nonneg_left hr (div_nonneg
    (prod_nonneg fun _ _ => hs.nn _) hp.le)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,poly_fin,←prod_pow,←prod_mul_distrib]
  exact prod_pair h (fun _ _ => mul_nonneg (hs.nn _) (sq_nonneg _))
    (fun e he' i hi => hs.tail e (he e he') j (hs.sub (hd hj)) i (hd hi))

theorem charge (hs : Separator W g (I ∪ D) U) (hg : ∀ i, 0 ≤ g i)
    (hd : Disjoint I D) (hi : Disjoint I E) (he : ∀ e ∈ E, e ∉ W) (h : E.card = D.card) :
    loss (I ∪ D) U (I ∪ E).val ≤ 2 * W.card * ∏ e ∈ E, g e := by
  have hv : (I ∪ E).val = I.val + E.val := by rw [← disjUnion_eq_union I E hi,disjUnion_val]
  have hb : bonus (I ∪ D) U (I ∪ E).val = (∏ e ∈ E, U e) / ∏ i ∈ D, U i := by
    have hk : (I ∪ E).val.card = (I ∪ D).card := by
      rw [card_val,card_union_of_disjoint hi,card_union_of_disjoint hd,h]
    rw [bonus,marked,ite_eq_left hk]
    change (∏ i ∈ I ∪ E, U i) / _ = _
    rw [prod_union hi,prod_union hd,mul_div_mul_left _ _ (prod_pos
      (fun i hi => hs.pos i (mem_union_left D hi))).ne']
  rw [loss,hb,hv,cancel_cost hd,cost,mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hd' : D ⊆ I ∪ D := subset_union_right
  refine (sum_le_sum (exterior_res hs hd' he h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (hd'.trans hs.sub))
    (prod_nonneg fun _ _ => hg _)

end Mimics.Pattern
