module

public import Mimics.Patterns
public import Mimics.Sample
public import Mimics.Border

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Matrix
variable {a : ℝ} {P : Measure Counts}

def mat (a : ℝ) (S : Finset ℤ) := Arc.block a (fun j : S => j.val)

theorem diag_k (a : ℝ) (i : ℤ) : Kernel a i i = a := by simp [Kernel,Work2.sineKernel_zero]

theorem mass_any {ι : Type} [Fintype ι] [DecidableEq ι] (h : Sampled a P)
    (s : ι → ℤ) (hs : Function.Injective s) :
    P.real {N | ∀ j, N (s j) = 1} = (Arc.block a s).det := by
  have ht := Binary.labelled (Binary.decodes h) s hs
  rw [map_measureReal_apply Binary.decode_meas (by
    have he : Binary.test s = Binary.hit (univ.image s) := by
      ext x; simp [Binary.test,Binary.hit]
    rw [he]
    exact (Binary.hit_clopen _).1.measurableSet)] at ht
  have he : Binary.decode ⁻¹' Binary.test s = {N : Counts | ∀ j, N (s j) = 1} := by
    ext N
    simp [Binary.test,Binary.decode]
  rw [he] at ht
  exact ht

theorem inv_mat (ha : 0 < a) (S : Finset ℤ) : IsUnit (mat a S) :=
  (Arc.lower ha _ Subtype.val_injective).isUnit

def defect (a : ℝ) (i j k : ℤ) :=
  (Kernel a i j - if i = j then 1 else 0) * Kernel a k i

def adjust (a : ℝ) (S : Finset ℤ) (i : ℤ) :=
  ∑ k : S, ∑ j : S, (mat a S)⁻¹ j k * defect a i j k

theorem outside (ha : 0 < a) (h : Sampled a P) (S : Finset ℤ) {i : ℤ} (hi : i ∉ S) :
    P.real (Binary.occupied (insert i S)) = (mat a S).det * (a - adjust a S i) := by
  let s := Sum.elim (fun _ : Unit => i) (fun j : S => j.val)
  have hs : Function.Injective s := by
    rintro (⟨⟩|x) (⟨⟩|y) he
    · rfl
    · exact (hi ((show i = y.val from he).symm ▸ y.property)).elim
    · exact (hi ((show x.val = i from he) ▸ x.property)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have he : Binary.occupied (insert i S) = {N : Counts | ∀ j, N (s j) = 1} := by
    ext N
    simp [Binary.occupied,s,Sum.forall]
  let U : Matrix Unit Unit ℝ := .of fun _ _ => Kernel a i i
  let V : Matrix Unit S ℝ := .of fun _ k => Kernel a i k
  let W : Matrix S Unit ℝ := .of fun j _ => Kernel a j i
  have hb : Arc.block a s = fromBlocks U V W (mat a S) := by
    ext (j|j) (k|k) <;> rfl
  let _ := (inv_mat ha S).invertible
  rw [he,mass_any h s hs,hb,det_fromBlocks₂₂,det_unique (n:=Unit),Matrix.sub_apply,invOf_eq_nonsing_inv]
  simp only [U,V,W,of_apply,diag_k,Matrix.mul_apply,sum_mul,adjust,defect]
  congr 2
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  have hj : i ≠ j.val := fun e => hi (e.symm ▸ j.property)
  rw [ite_eq_right hj]
  ring

theorem inside (ha : 0 < a) (S : Finset ℤ) {i : ℤ} (hi : i ∈ S) :
    adjust a S i = a-1 := by
  let b : S := ⟨i,hi⟩
  let K := mat a S
  let _ := (inv_mat ha S).invertible
  have he : K⁻¹ * K = 1 := by rw [←invOf_eq_nonsing_inv,invOf_mul_self]
  rw [adjust,sum_comm]
  have hh (j : S) : ∑ k : S, K⁻¹ j k * defect a i j k =
      (Kernel a i j - if i = j.val then 1 else 0) * (1 : Matrix S S ℝ) j b := by
    rw [←he,Matrix.mul_apply,mul_sum]
    apply sum_congr rfl
    intro k _
    unfold defect
    change _ = _ * (_ * Kernel a k i)
    ring
  rw [sum_congr rfl (fun j _ => hh j)]
  simp [Matrix.one_apply,b,diag_k]

theorem anchor_site (ha : 0 < a) (h : Sampled a P) (S : Finset ℤ) (i : ℤ) :
    P.real (Binary.occupied (insert i S)) = (mat a S).det * (a - adjust a S i) := by
  by_cases hi : i ∈ S
  · rw [inside ha S hi,insert_eq_of_mem hi,sub_sub_cancel,mul_one]
    exact h.2.2 S
  exact outside ha h S hi

end Mimics.Coupling
