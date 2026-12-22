module
public import Mimics.DetError12

@[expose] public section
noncomputable section
open Matrix Finset Mimics.Gaps
namespace Mimics.Cert
set_option maxHeartbeats 1000000

def entries (u v : ℕ) (r : ℕ → ℤ) (k : ℕ → ℕ) :=
  decide (0 < u ∧ u < v) && decide (r 0*v = ((v:ℤ)-u)*scale) &&
    throughout (fun j => validEntry u v (j+1) (k (j+1)) (r (j+1))) 21

def minors (r d : ℕ → ℤ) (c : ℕ → ℕ → ℤ) :=
  decide (d 0 = 1) &&
    throughout (fun j => equations r j (d j) (d (j+1)) (c j)) 22

variable {u v : ℕ} {r d : ℕ → ℤ} {k : ℕ → ℕ} {c : ℕ → ℕ → ℤ}

theorem minor_eq (hc : minors r d c = true) (n : ℕ) (hn : n ≤ 22) :
    (toe r n).det = d n := by
  rw [minors,Bool.and_eq_true] at hc
  induction n with
  | zero => rw [det_fin_zero,of_decide_eq_true hc.1]
  | succ j ih => exact schur (ih (by omega)) (checked hc.2 j hn)

theorem entry_spec (hw : entries u v r k = true) :
    (u/(v:ℝ)) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ j, j < 22 → |exactEntry (u/(v:ℝ)) j - (r j:ℝ)/scale| ≤ eps := by
  simp only [entries,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hu,hv⟩,hr⟩,ht⟩ := hw
  have hv' := hu.trans hv
  constructor
  · exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hv)⟩
  intro j hj
  cases j with
  | zero =>
    have he : (r 0:ℝ) * v = ((v:ℝ)-u)*scale := by exact_mod_cast hr
    have hp := scale_pos
    have hh : 1 - u/(v:ℝ) = (r 0:ℝ)/scale := by field_simp;linarith
    rw [exactEntry,ite_eq_left rfl,hh,sub_self,abs_zero]
    exact eps_pos.le
  | succ j => exact entry_error hv' (Nat.succ_pos _) (checked ht j (by omega))

def rounded (r : ℕ → ℤ) (n : ℕ) : Square n :=
  (scale:ℝ)⁻¹ • ((toe r n).map fun x => (x:ℝ))

theorem minor_error (hw : entries u v r k = true) (hc : minors r d c = true)
    (n : ℕ) (hn : n ≤ 22) : |voidDet n (u/(v:ℝ)) - (d n:ℝ)/(scale:ℝ)^n| ≤ delta := by
  obtain ⟨ha,he⟩ := entry_spec hw
  have hr : (rounded r n).det = (d n:ℝ)/(scale:ℝ)^n := by
    rw [rounded,det_smul,Fintype.card_fin,←Int.cast_det,minor_eq hc n hn,inv_pow,div_eq_inv_mul]
  rw [←hr,voidDet]
  apply det_error hn (true_rows ha _)
  intro i j
  rw [agrees ha.1,rounded,Matrix.smul_apply,Matrix.map_apply,toe,Matrix.of_apply,
    smul_eq_mul,←div_eq_inv_mul]
  exact he _ (by unfold gap;omega)

def partialZ (d : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) (0) (fun n acc => acc * scale + (-1:ℤ)^n * d (n+1))

theorem partialZ_succ (d : ℕ → ℤ) (n : ℕ) :
    partialZ d (n+1) = partialZ d n * scale + (-1:ℤ)^n * d (n+1) := rfl

theorem partial_exact (d : ℕ → ℤ) (n : ℕ) :
    (partialZ d n:ℝ) / (scale:ℝ)^n =
    alt (fun i => (d (i+1):ℝ) / (scale:ℝ)^(i+1)) n := by
  induction n with
  | zero => simp [partialZ,alt]
  | succ n ih =>
    rw [partialZ_succ,alt_step,←ih,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,Int.cast_neg,Int.cast_one,pow_succ]
    have := scale_pos
    field_simp

theorem sum_error (hw : entries u v r k = true) (hc : minors r d c = true)
    (n : ℕ) (hn : n ≤ 22) :
    |alt (fun i => voidDet (i+1) (u/(v:ℝ))) n - (partialZ d n:ℝ) / (scale:ℝ)^n| ≤ n*delta := by
  rw [partial_exact, alt,alt,←sum_sub_distrib]
  have hs := abs_sum_le_sum_abs
    (fun i => (-1:ℝ)^i*voidDet (i+1) (u/(v:ℝ)) - (-1:ℝ)^i*((d (i+1):ℝ)/(scale:ℝ)^(i+1))) (range n)
  apply le_trans hs
  calc
    _ ≤ ∑ _i ∈ range n, delta := by
      refine sum_le_sum fun i hi => ?_
      rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact minor_error hw hc _ (by have := mem_range.mp hi;omega)
    _ = _ := by simp

end Mimics.Cert
