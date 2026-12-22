module

public import Mimics.ResidueSpec

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


@[simp] theorem poly_cons (e : ℤ) (E : Multiset ℤ) (x : ℝ) :
    poly (e ::ₘ E) x = (x - e)*poly E x := by simp [poly]

theorem poly_insert (hd : d ∉ D) (x : ℝ) :
    poly (insert d D).val x = (x-d)*poly D.val x := by
  rw [insert_val_of_notMem hd,poly_cons]

theorem poly_fin (D : Finset ℤ) (x : ℝ) :
    poly D.val x = ∏ i ∈ D, (x-i) := rfl

theorem poly_nz (hx : ∀ j ∈ D, x ≠ (j:ℝ)) : poly D.val x ≠ 0 := by
  rw [poly_fin]
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx j hj)

theorem poly_hit (he : e ∈ E) : poly E e = 0 := by
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [poly_cons,sub_self,zero_mul]

theorem apart (hd : d ∉ D) (hi : i ∈ D) : (d:ℝ) - i ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (show d ≠ i from fun h => hd (h.symm ▸ hi)))

theorem denom_nz (D : Finset ℤ) (i : ℤ) : denom D i ≠ 0 :=
  poly_nz fun _ hj => sub_ne_zero.mp (apart (notMem_erase _ _) hj)

theorem res_first (hd : d ∉ D) (e : ℤ) (E : Multiset ℤ) :
    res (insert d D) (e ::ₘ E) d = ((d:ℝ)-e)*(poly E d / poly D.val d) := by
  rw [res,denom,erase_insert hd,poly_cons,mul_div_assoc]

theorem res_old (hd : d ∉ D) (hi : i ∈ D) (e : ℤ) (E : Multiset ℤ) :
    res (insert d D) (e ::ₘ E) i = res D E i - ((d:ℝ)-e)*(res D E i/(d-i:ℝ)) := by
  have hh := apart hd hi
  have hn : (i:ℝ)-d ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hh).symm
  have ht : d ∉ D.erase i := fun h => hd (mem_of_mem_erase h)
  simp only [res,denom,erase_insert_of_ne (show d ≠ i from fun h => hd (h.symm ▸ hi)),
    poly_cons,poly_insert ht]
  have hq : poly (D.erase i).val i ≠ 0 := denom_nz _ _
  field_simp
  ring

end Mimics.Pattern
