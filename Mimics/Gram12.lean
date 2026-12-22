module

public import Mimics.Alternating12
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section
open Finset Matrix
namespace Mimics.Cert
set_option maxHeartbeats 600000
variable {n : ℕ}
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def small (B : Square n) (c : ℝ) := ∀ i, ∑ j, (B i j)^2 ≤ c^2

theorem contraction {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef) (hb : (1 - A).PosSemidef) :
    small A 1 := by
  have hs := hb.mul_mul_conjTranspose_same A
  have ht := ha.mul_mul_conjTranspose_same (1-A)
  rw [ha.isHermitian.eq] at hs
  rw [hb.isHermitian.eq] at ht
  have he : A * (1-A) * A + (1-A) * A * (1-A) = A - A * Aᴴ := by
    rw [ha.isHermitian.eq]
    noncomm_ring
  have hu := hs.add ht
  rw [he] at hu
  intro i
  have hlo := hu.diag_nonneg (i:=i)
  have hhi := hb.diag_nonneg (i:=i)
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,← sq] at hlo hhi
  linarith

theorem true_rows {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    small (1 - Arc.block a (Gaps.sites n)) 1 := by
  apply contraction (Arc.upper ha _ (Gaps.sites_inj n)).posSemidef
  rw [sub_sub_cancel]
  exact (Arc.lower ha.1 _ (Gaps.sites_inj n)).posSemidef

theorem gram_bound {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hp : A.PosSemidef) (hc : 0 < c)
    (hd : ∀ i, A i i ≤ c) : A.det ≤ c^n := by
  let e := hp.isHermitian.eigenvalues
  have he (i) : 0 ≤ e i := hp.eigenvalues_nonneg _
  have ht : A.trace = ∑ i, e i := hp.isHermitian.trace_eq_sum_eigenvalues
  have hs : (∑ i, (e i/c - 1)) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div, ← ht]
    have hk : A.trace ≤ ∑ _i : Fin n, c := sum_le_sum (fun i _ => hd i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hk ⊢
    exact sub_nonpos.mpr ((div_le_iff₀ hc).mpr hk)
  rw [hp.isHermitian.det_eq_prod_eigenvalues]
  change ∏ i, e i ≤ _
  calc
    _ ≤ ∏ i, c * Real.exp (e i/c-1) := by
      refine prod_le_prod₀ (fun i _ => he i) fun i _ => ?_
      rw [mul_comm,← div_le_iff₀ hc]
      linarith [Real.add_one_le_exp (e i/c - 1)]
    _ ≤ c^n := by
      rw [prod_mul_distrib, ← Real.exp_sum,prod_const,card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hs)

theorem row_det {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c) (h : small A c) :
    |A.det| ≤ c^n := by
  have he : (A*Aᴴ).det ≤ (c^2)^n := by
    apply gram_bound (posSemidef_self_mul_conjTranspose A) (by positivity)
    intro i
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,← sq] using h i
  rw [det_mul,det_conjTranspose,star_trivial,← sq,pow_right_comm] at he
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

end Mimics.Cert
