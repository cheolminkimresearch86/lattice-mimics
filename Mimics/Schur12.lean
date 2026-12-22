module

public import Mimics.Alternating12

@[expose] public section
noncomputable section
open Finset Matrix
namespace Mimics.Cert

def throughout (p : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) (true) (fun n acc => acc && p n)

theorem throughout_succ (p : ℕ → Bool) (n : ℕ) :
    throughout p (n+1) = (throughout p n && p n) := rfl

theorem checked {p : ℕ → Bool} {n : ℕ} (h : throughout p n = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [throughout_succ,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact h.2
    exact ih h.1 _ h'

def zsum (p : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) (0) (fun n acc => acc + p n)

theorem zsum_succ (p : ℕ → ℤ) (n : ℕ) :
    zsum p (n+1) = zsum p n + p n := rfl

theorem zsum_eq (p : ℕ → ℤ) (n : ℕ) :
    zsum p n = ∑ i : Fin n, p i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [zsum]
  | succ n ih => rw [zsum_succ,sum_range_succ,ih]

def gap (i j : ℕ) := i-j+(j-i)

def toe (r : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => r (gap i.val j.val)

def equations (r : ℕ → ℤ) (n : ℕ) (d e : ℤ) (c : ℕ → ℤ) : Bool :=
  decide (d ≠ 0) &&
  decide (r 0*d - zsum (fun j => r (j+1)*c j) n = e) &&
  throughout (fun i => decide (zsum (fun j => r (gap i j)*c j) n = r (i+1)*d)) n

theorem schur {r : ℕ → ℤ} {n : ℕ} {d e : ℤ} {c : ℕ → ℤ}
    (hd : (toe r n).det = d) (hc : equations r n d e c = true) :
    (toe r (n+1)).det = e := by
  simp only [equations,Bool.and_eq_true,decide_eq_true_eq] at hc
  let A := toe r (n+1)
  let x : Fin (n+1) → ℤ := Fin.cons d (fun j => -c j.val)
  have h0 : x 0 = d := by simp [x]
  have hx (j : Fin n) : x j.succ = -c j.val := by simp [x]
  have hs : A *ᵥ x = Pi.single 0 e := by
    funext i
    rw [mulVec,dotProduct,Fin.sum_univ_succ,h0]
    cases i using Fin.cases with
    | zero =>
      have h := hc.1.2
      rw [zsum_eq,sub_eq_add_neg,← Finset.sum_neg_distrib] at h
      simp only [Pi.single_eq_same,hx,A,toe,Matrix.of_apply,Fin.val_zero,Fin.val_succ,
        gap,Nat.zero_sub,Nat.sub_zero,zero_add,add_zero,mul_neg]
      exact h
    | succ i =>
      have h := of_decide_eq_true (checked hc.2 i i.isLt)
      rw [zsum_eq] at h
      simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero i),hx,A,toe,Matrix.of_apply,
        Fin.val_zero,Fin.val_succ,gap,Nat.zero_sub,Nat.sub_zero,add_zero,
        Nat.succ_sub_succ_eq_sub,mul_neg,Finset.sum_neg_distrib]
      simp only [gap] at h
      rw [h,add_neg_cancel]
  have ha : A.adjugate 0 0 = d := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero,add_zero,pow_zero,one_mul,Fin.succAbove_zero]
    have hu : A.submatrix Fin.succ Fin.succ = toe r n := by
      ext i j
      simp [A,toe,gap]
    rw [hu,hd]
  have ht := congrArg (fun v => A.adjugate *ᵥ v) hs
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_single] at ht
  have h := congrFun ht 0
  simp only [Pi.smul_apply,smul_eq_mul,h0,ha,Matrix.col_apply] at h
  change A.det * d = d * e at h
  rw [mul_comm d e] at h
  exact mul_right_cancel₀ hc.1.1 h

end Mimics.Cert
