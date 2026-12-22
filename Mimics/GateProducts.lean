module

public import Mimics.GateSlope

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


open Labels
def jump (j y : Fin M) (u : ℝ) :=
  log |factor M u j.val| - log |factor M u y.val|

def zShift (T : Finset (Fin M)) (j y : Fin M) :=
  ∑ k ∈ range M, (mark T k:ℝ) * jump j y (half k)

def pShift (T : Finset (Fin M)) (j y : Fin M) :=
  ∑ k ∈ T.erase y, jump j y k.val

theorem perturb_abs (T : Finset (Fin M)) (j : Fin M) :
    |perturb T j| = ∏ k ∈ range M, |factor M (half k) j.val| ^ mark T k := by
  have hh (n : ℕ) : |mask M (roots (mark T) half n) j.val| =
      ∏ k ∈ range n, |factor M (half k) j.val| ^ mark T k := by
    induction n with
    | zero => simp [roots_empty,mask_nil]
    | succ k ih => rw [mask_step,abs_mul,abs_pow,ih,prod_range_succ]
  simpa only [perturb,signHigh,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,high,half] using!
    hh M

theorem perturb_log (T : Finset (Fin M)) (j : Fin M) (hj : perturb T j ≠ 0) :
    log |perturb T j| =
      ∑ k ∈ range M, (mark T k:ℝ) * log |factor M (half k) j.val| := by
  have h := abs_ne_zero.mpr hj
  rw [perturb_abs,prod_ne_zero_iff] at h
  rw [perturb_abs,Real.log_prod h]
  simp only [Real.log_pow]

theorem z_ratio (he : M%2=0) {T : Finset (Fin M)} {y : Fin M} (hy : y ∈ T)
    (j : Fin M) : |perturb T j / perturb T y| ≤ exp (zShift T j y) := by
  have hn := (perturb_pos he hy).ne'
  by_cases h : perturb T j = 0
  · rw [h,zero_div,abs_zero];exact (exp_pos _).le
  have hh : zShift T j y = log (|perturb T j| / |perturb T y|) := by
    rw [Real.log_div (abs_ne_zero.mpr h) (abs_ne_zero.mpr hn),perturb_log _ _ h,perturb_log _ _ hn]
    simp only [zShift,jump,mul_sub,sum_sub_distrib]
  rw [hh,exp_log (div_pos (abs_pos.mpr h) (abs_pos.mpr hn)),abs_div]

theorem gate_prod (hL : 0 < L) {x : Fin t → Fin M} (hx : Function.Injective x)
    (j : Fin M) : base x j = ∏ k ∈ sitesOf x, ‖node j - node k‖^2 := by
  rw [base,← eval_gate hx hL,field,norm_prod,← prod_pow]
  have h : harmonic L 1 (point M L j) = node j := by
    rw [point,harmonic_grid hL]
    simpa using mode_nat j 1
  rw [h]

theorem diff_log {j k : Fin M} (h : j ≠ k) :
    log ‖node j - node k‖ = log 2 + log |factor M k.val j.val| := by
  have hp : 0 < ‖node j - node k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (node_inj.ne h))
  rw [chord] at hp ⊢
  exact Real.log_mul two_ne_zero (pos_of_mul_pos_right hp two_pos.le).ne'

theorem gate_log_ratio {T : Finset (Fin M)} {j y : Fin M} (hj : j ∉ T) :
    (∏ k ∈ T.erase y, ‖node y - node k‖^2) =
    (∏ k ∈ T.erase y, ‖node j - node k‖^2) * exp (-2*pShift T j y) := by
  have h1 (k : Fin M) (hk : k ∈ T.erase y) : y ≠ k := (mem_erase.mp hk).1.symm
  have h2 (k : Fin M) (hk : k ∈ T.erase y) : j ≠ k :=
    fun e => hj (e ▸ (mem_erase.mp hk).2)
  have hg (i : Fin M) (h : ∀ k ∈ T.erase y, i ≠ k) :
      0 < ∏ k ∈ T.erase y, ‖node i - node k‖ ^ 2 :=
    prod_pos fun k hk => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (node_inj.ne (h k hk)))) _
  have hp := hg y h1
  have hq := hg j h2
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (mul_pos hq (exp_pos _)))
  rw [Real.log_mul hq.ne' (exp_pos _).ne', Real.log_exp,
    Real.log_prod (prod_ne_zero_iff.mp hp.ne'),Real.log_prod (prod_ne_zero_iff.mp hq.ne'),
    pShift,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [Real.log_pow,Real.log_pow,diff_log (h1 _ hk),diff_log (h2 _ hk),jump]
  push_cast
  ring

end Mimics.Quad
