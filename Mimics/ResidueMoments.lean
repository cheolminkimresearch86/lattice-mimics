module

public import Mimics.ResidueRational

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


def msum (E : Multiset ℤ) (g : ℤ → ℝ) := (E.map g).sum

theorem split_equal (h : E.card = (insert d D).card) (hd : d ∉ D) :
    ∃ e T, E = e ::ₘ T ∧ T.card = D.card := by
  rw [card_insert_of_notMem hd] at h
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : E.card > 0)
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.card_cons] at h
  exact ⟨e,T,rfl,Nat.succ.inj h⟩

theorem res_total (h : E.card = D.card) (o : ℝ) :
    ∑ i ∈ D, res D E i = ∑ i ∈ D, ((i:ℝ)-o) - msum E (fun i => (i:ℝ)-o) := by
  induction D using Finset.induction_on generalizing E with
  | empty =>
    have he : E = 0 := Multiset.card_eq_zero.mp h
    simp [he,msum]
  | @insert d D hd ih =>
    obtain ⟨e,T,rfl,ht⟩ := split_equal h hd
    have hs := diag_sum hd e (fun _ => 1) (rational ht fun _ hi => sub_ne_zero.mp (apart hd hi))
    simp only [mul_one,sub_self,mul_zero,sum_const_zero,add_zero] at hs
    rw [hs,ih ht,sum_insert hd]
    simp only [msum,Multiset.map_cons,Multiset.sum_cons]
    ring

theorem res_second (h : E.card = D.card) (o : ℝ) :
    2 * ∑ i ∈ D, res D E i * ((i:ℝ)-o) =
      (∑ i ∈ D, ((i:ℝ)-o)^2) - msum E (fun i => ((i:ℝ)-o)^2) + (∑ i ∈ D, res D E i)^2 := by
  induction D using Finset.induction_on generalizing E with
  | empty =>
    have he : E = 0 := Multiset.card_eq_zero.mp h
    simp [he,msum]
  | @insert d D hd ih =>
    obtain ⟨e,T,rfl,ht⟩ := split_equal h hd
    have hs := diag_sum hd e (fun i => (i:ℝ)-o)
      (rational ht fun _ hi => sub_ne_zero.mp (apart hd hi))
    have he : ∀ i ∈ D, res D T i / (d-i:ℝ) * ((d-o:ℝ)-(i-o:ℝ)) = res D T i :=
      fun i hi => by rw [sub_sub_sub_cancel_right,div_mul_cancel₀ _ (apart hd hi)]
    rw [sum_congr rfl he] at hs
    rw [hs,mul_add,ih ht,res_total h o,res_total ht o,sum_insert hd,sum_insert hd]
    simp only [msum,Multiset.map_cons,Multiset.sum_cons]
    ring

theorem res_zero (h : E.card = D.card) (he : e ∈ E) (hd : e ∉ D) :
    ∑ i ∈ D, res D E i / (e-i:ℝ) = -1 := by
  have hs := rational h (x:=e) fun _ hi => sub_ne_zero.mp (apart hd hi)
  rw [poly_hit he,zero_div] at hs
  linarith

theorem res_lower (h : E.card = D.card) (o : ℝ) :
    (∑ i ∈ D, ((i:ℝ)-o)^2) - msum E (fun i => ((i:ℝ)-o)^2) ≤
      2 * ∑ i ∈ D, res D E i * ((i:ℝ)-o) := by
  rw [res_second h]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Mimics.Pattern
