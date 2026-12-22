module

public import Mimics.ResidueStep

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


theorem diag_sum (hd : d ∉ D) (e : ℤ) (g : ℤ → ℝ)
    (hi : poly E d / poly D.val d = 1 + ∑ i ∈ D, res D E i / (d-i:ℝ)) :
    ∑ i ∈ insert d D, res (insert d D) (e ::ₘ E) i * g i =
      (∑ i ∈ D, res D E i * g i) +
        ((d:ℝ)-e) * (g d + ∑ i ∈ D, res D E i / (d-i:ℝ) * (g d - g i)) := by
  rw [sum_insert hd,res_first hd,hi,mul_add _ 1,mul_one,add_mul,mul_sum,sum_mul,
    mul_add ((d:ℝ)-e) (g d),mul_sum]
  rw [add_assoc,←sum_add_distrib,add_left_comm (∑ i ∈ D, res D E i * g i),←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i h => ?_
  rw [res_old hd h]
  ring

theorem rational_step (hd : d ∉ D) (hx : ∀ i ∈ insert d D, x ≠ (i:ℝ))
    (e : ℤ) (hi : poly E d / poly D.val d = 1 + ∑ i ∈ D, res D E i / (d-i:ℝ))
    (ht : poly E x / poly D.val x = 1 + ∑ i ∈ D, res D E i / (x-i)) :
    poly (e ::ₘ E) x / poly (insert d D).val x =
      1 + ∑ i ∈ insert d D, res (insert d D) (e ::ₘ E) i / (x-i) := by
  have hxd := sub_ne_zero.mpr (hx d (mem_insert_self _ _))
  have ht' := diag_sum hd e (fun j => (x-(j:ℝ))⁻¹) hi
  have he : ∀ i ∈ D, res D E i / (d-i:ℝ) * ((x-d)⁻¹ - (x-i)⁻¹) =
      res D E i / (x-i) * (x-d)⁻¹ := by
    intro i h
    have ho := apart hd h
    have hxi := sub_ne_zero.mpr (hx i (mem_insert_of_mem h))
    field_simp
    ring
  simp only [←div_eq_mul_inv] at ht'
  rw [ht',sum_congr rfl he,←sum_mul,poly_cons,poly_insert hd]
  rw [mul_div_mul_comm,ht]
  field_simp
  ring

theorem rational (h : E.card = D.card) (hx : ∀ i ∈ D, x ≠ (i:ℝ)) :
    poly E x / poly D.val x = 1 + ∑ i ∈ D, res D E i / (x-i) := by
  induction D using Finset.induction_on generalizing E x with
  | empty =>
    have he : E = 0 := Multiset.card_eq_zero.mp h
    simp [he,poly]
  | @insert d D hd ih =>
    rw [card_insert_of_notMem hd] at h
    obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : E.card > 0)
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Multiset.card_cons] at h
    exact rational_step hd hx e (ih (Nat.succ.inj h) (fun _ hi => sub_ne_zero.mp (apart hd hi)))
      (ih (Nat.succ.inj h) fun i hi => hx i (mem_insert_of_mem hi))

end Mimics.Pattern
