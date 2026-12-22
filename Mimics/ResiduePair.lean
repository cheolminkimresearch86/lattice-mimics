module

public import Mimics.ResidueBox
public import Mimics.ResidueMoments

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


theorem box_sign (n : ℕ) (h : e ≤ f) :
    (∑ j ∈ Icc (e-(n:ℤ)) (f+(n:ℤ)), pole e j) ≤ 0 ∧
    0 ≤ ∑ j ∈ Icc (e-(n:ℤ)) (f+(n:ℤ)), pole f j := by
  let U := Icc (e-(n:ℤ)) (f+(n:ℤ))
  have he : box e n ⊆ U := by simp only [box,U,subset_iff,mem_Icc];omega
  have hf : box f n ⊆ U := by simp only [box,U,subset_iff,mem_Icc];omega
  constructor
  · have hn : ∑ j ∈ U \ box e n, pole e j ≤ 0 := by
      refine sum_nonpos fun j hj => inv_nonpos.mpr (sub_nonpos.mpr ?_)
      have h1 := mem_Icc.mp (mem_sdiff.mp hj).1
      have h2 : j ∉ Icc (e-(n:ℤ)) (e+(n:ℤ)) := (mem_sdiff.mp hj).2
      rw [mem_Icc] at h2
      exact_mod_cast (by omega : e ≤ j)
    rwa [sum_sdiff_eq_sub he,antisym,sub_zero] at hn
  · rw [←antisym f n]
    refine sum_le_sum_of_subset_of_nonneg hf fun j hj hn => inv_nonneg.mpr (sub_nonneg.mpr ?_)
    simp only [box,mem_Icc] at hj hn
    exact_mod_cast (by omega : j ≤ f)

theorem pair_sq (h : e+2 ≤ f) (he : e ∉ D) (hf : f ∉ D) :
    ∑ i ∈ D, (pole e i + pole f i)^2 < 8 := by
  obtain ⟨n,hn⟩ := box_exists e D
  let U := Icc (e-(n:ℤ)) (f+(n:ℤ))
  let V := (U.erase e).erase f
  have h1 : e ∈ U := mem_Icc.mpr (by omega)
  have h2 : f ∈ U.erase e := mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have ht : D ⊆ V := by
    intro i hi
    have hx := mem_Icc.mp (hn hi)
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_Icc.mpr (by omega)⟩⟩ <;>
      rintro rfl <;> contradiction
  obtain ⟨ha,hb⟩ := box_sign n (e:=e) (f:=f) (by omega)
  let w : ℝ := f - (e:ℝ)
  have hw : 2 ≤ w := by unfold w; linarith [show (e:ℝ)+2 ≤ f by exact_mod_cast h]
  have hi : w⁻¹ ≤ 1/2 := by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) hw
  have hv : ∑ j ∈ V, (pole e j - pole f j) ≤ 1 := by
    rw [sum_sub_distrib]
    have hes : (∑ j ∈ V, pole e j) + pole e f + pole e e = ∑ j ∈ U, pole e j := by
      rw [sum_erase_add _ _ h2,sum_erase_add _ _ h1]
    have hfs : (∑ j ∈ V, pole f j) + pole f f + pole f e = ∑ j ∈ U, pole f j := by
      rw [sum_erase_add _ _ h2,sum_erase_add _ _ h1]
    have hn' : pole e f = -w⁻¹ := by unfold pole w; rw [←inv_neg,neg_sub]
    have hz (k : ℤ) : pole k k = 0 := by simp [pole]
    change (∑ j ∈ U, pole e j) ≤ 0 at ha
    change 0 ≤ ∑ j ∈ U, pole f j at hb
    rw [hn',hz] at hes
    rw [hz,show pole f e = w⁻¹ by rfl] at hfs
    linarith
  have hm : w * (∑ j ∈ V, pole e j * pole f j) ≤ 1 := by
    rw [mul_sum]
    refine le_of_eq_of_le (sum_congr rfl ?_) hv
    intro j hj
    have hj' := mem_erase.mp hj
    have hu := mem_erase.mp hj'.2
    have hx : (e:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.1.symm)
    have hy : (f:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj'.1.symm)
    unfold pole w
    field_simp
    ring
  have hm' : (∑ j ∈ V, pole e j * pole f j) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < w)
    linarith
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _))
  simp only [add_sq, sum_add_distrib,mul_assoc,←mul_sum]
  linarith [pole_sq V e,pole_sq V f]

theorem separated (h : E.card = D.card) (he : e ∈ E) (hf : f ∈ E)
    (hd : ∀ k ∈ E, k ∉ D) (hg : e+2 ≤ f) : 1/2 < cost D E := by
  have hs := sum_mul_sq_le_sq_mul_sq D (res D E) (fun i => pole e i + pole f i)
  have hy : (∑ i ∈ D, res D E i * (pole e i + pole f i)) = -2 := by
    simp only [mul_add,pole,←div_eq_mul_inv,sum_add_distrib,res_zero h he (hd _ he),res_zero h hf (hd _ hf)]
    norm_num
  rw [hy] at hs
  have hh := pair_sq hg (hd _ he) (hd _ hf)
  have h0 : 0 ≤ cost D E := sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < cost D E := lt_of_le_of_ne h0 (fun hz => by
    rw [←cost,←hz] at hs;norm_num at hs)
  rw [←cost] at hs
  nlinarith [mul_lt_mul_of_pos_left hh hn]

end Mimics.Pattern
