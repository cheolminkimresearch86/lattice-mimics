module
public import Mimics.Gram12
public import Mimics.Entry12

@[expose] public section
noncomputable section
open Matrix Finset
namespace Mimics.Cert
set_option maxHeartbeats 1000000
variable {n : ℕ}
def eps : ℝ := 1/(unit:ℝ)
def rad := 22*eps
def delta := 22*rad*(1+rad)^21

theorem eps_pos : 0 < eps := one_div_pos.mpr (by exact_mod_cast unit_pos)
theorem rad_pos : 0 < rad := mul_pos (by norm_num) eps_pos

theorem shifted_norm {A : Square n} (hn : n ≤ 22) (h : small A 1)
    {i : Fin n} (x : Fin n → ℝ) (hx : ∀ j, |A i j - x j| ≤ eps) :
    ∑ j, (x j)^2 ≤ (1+rad)^2 := by
  have he := eps_pos
  have hr := h i
  have hb (j) : (x j)^2 ≤ (A i j)^2 + (2*eps+eps^2) := by
    have hs : (A i j)^2 ≤ (1:ℝ)^2 := (single_le_sum (f:=fun k => (A i k)^2)
      (fun k _ => sq_nonneg _) (mem_univ j)).trans hr
    have ht : |A i j| ≤ 1 := le_of_sq_le_sq (by rwa [sq_abs]) (by norm_num)
    have hu : |x j| ≤ |A i j| + eps := by
      have hf := hx j
      rw [abs_sub_comm] at hf
      linarith [abs_sub_abs_le_abs_sub (x j) (A i j)]
    have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hv
    nlinarith [sq_abs (A i j),mul_le_mul_of_nonneg_right ht he.le]
  refine le_trans (sum_le_sum fun j _ => hb j) ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnn : (n:ℝ) ≤ 22 := by exact_mod_cast hn
  unfold rad
  nlinarith [mul_le_mul_of_nonneg_right hnn (by positivity : 0 ≤ 2*eps+eps^2)]

theorem single_det_error {A : Square n} (hn : n ≤ 22) (h : small A (1+rad)) (i : Fin n)
    (x : Fin n → ℝ) (hx : ∀ j, |A i j - x j| ≤ eps) :
    |A.det - (A.updateRow i x).det| ≤ rad*(1+rad)^21 := by
  let t := (1+rad)/rad
  have hr := rad_pos
  have ht : 0 < t := by unfold t;positivity
  let B := A.updateRow i (t • (A i - x))
  have hb : small B (1+rad) := by
    intro k
    by_cases he : k=i
    · subst k
      unfold B
      rw [updateRow_self]
      have hw : t*eps = (1+rad)/22 := by
        unfold t rad
        have := eps_pos
        field_simp
      refine le_trans (sum_le_sum (g:=fun _ => ((1+rad)/22)^2) fun j _ => ?_) ?_
      · simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
        rw [←sq_abs,abs_mul,abs_of_pos ht,←hw]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hx j) ht.le) _
      · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hnn : (n:ℝ) ≤ 22 := by exact_mod_cast hn
        nlinarith [mul_le_mul_of_nonneg_right hnn (sq_nonneg (1+rad))]
    · unfold B
      rw [updateRow_ne he]
      exact h k
  have hy := (row_det (by positivity : 0 < 1+rad) hb).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+rad) hn)
  have hq : (A.updateRow i (A i - x)).det = A.det - (A.updateRow i x).det := by
    apply eq_sub_iff_add_eq.mpr
    rw [←det_updateRow_add,sub_add_cancel,updateRow_eq_self]
  unfold B at hy
  rw [det_updateRow_smul,hq,abs_mul,abs_of_pos ht] at hy
  rw [show rad*(1+rad)^21 = (1+rad)^22/t by unfold t;field_simp]
  exact (le_div_iff₀ ht).mpr (by rwa [mul_comm])

theorem det_error {A B : Square n} (hn : n ≤ 22) (h : small A 1)
    (he : ∀ i j, |A i j - B i j| ≤ eps) :
    |A.det - B.det| ≤ delta := by
  let F (s : Finset (Fin n)) : Square n := Matrix.of fun i => if i ∈ s then B i else A i
  have hf (s) : small (F s) (1+rad) := by
    intro i
    apply shifted_norm hn h (i:=i)
    intro j
    by_cases hi : i ∈ s
    · simpa [F,hi] using he i j
    simp [F,hi,eps_pos.le]
  have ht (s : Finset (Fin n)) : |A.det - (F s).det| ≤ s.card * (rad*(1+rad)^21) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : F ∅ = A := by ext i j;simp [F]
      simp [h0]
    | @insert i s hi ih =>
      have hh : F (insert i s) = (F s).updateRow i (B i) := by
        ext j k
        by_cases hj : j=i <;> simp [F,updateRow_apply,hj]
      rw [hh,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply le_trans (abs_sub_le _ (F s).det _)
      apply add_le_add ih
      apply single_det_error hn (hf s)
      intro j
      simpa [F,hi] using he i j
  have hu : F univ = B := by ext i j;simp [F]
  specialize ht univ
  rw [hu,card_univ,Fintype.card_fin] at ht
  unfold delta
  rw [mul_assoc 22]
  have := rad_pos
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))

end Mimics.Cert
