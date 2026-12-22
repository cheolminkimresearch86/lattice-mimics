module

public import Mimics.Extract
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

@[expose] public section
noncomputable section
namespace Mimics.Stable
open Finset Mimics.Cover Mimics.Thin
open scoped ComplexConjugate Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

open Polynomial

omit [Fintype ι] [DecidableEq ι] in
theorem lower_coeff {n L : ℕ} (hn : n ≤ L) {P : ℂ[X]} (ht : P.coeff L ≠ 0)
    (hf : ∀ z : ℂ, 0 ≤ z.im → P.eval z ≠ 0) : P.coeff n ≠ 0 := by
  induction n generalizing P L with
  | zero =>
    rw [coeff_zero_eq_eval_zero]
    exact hf 0 le_rfl
  | succ n ih =>
    cases L with
    | zero => omega
    | succ L =>
      have hd : 0 < P.degree :=
        lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos L) (le_degree_of_ne_zero ht)
      have hm : P.derivative.coeff L ≠ 0 := by
        rw [coeff_derivative]
        apply mul_ne_zero ht
        exact_mod_cast (Nat.succ_pos L).ne'
      have hD : P.derivative ≠ 0 := fun h => hm (by rw [h,coeff_zero])
      have h0 : P.rootSet ℂ ⊆ {z : ℂ | z.im < 0} := by
        intro z hz
        rw [mem_rootSet,coe_aeval_eq_eval] at hz
        exact lt_of_not_ge (fun h => hf z h hz.2)
      have h1 : Convex ℝ {z : ℂ | z.im < 0} := convex_halfSpace_lt Complex.imLm.isLinear 0
      have h2 (z : ℂ) (hz : 0 ≤ z.im) : P.derivative.eval z ≠ 0 := by
        intro he
        have hr : z ∈ P.derivative.rootSet ℂ := by
          rw [mem_rootSet,coe_aeval_eq_eval]
          exact ⟨hD,he⟩
        exact (not_lt.mpr hz) (convexHull_min h0 h1
          (rootSet_derivative_subset_convexHull_rootSet hd hr))
      have h3 := ih (Nat.le_of_succ_le_succ hn) hm h2
      rw [coeff_derivative] at h3
      exact left_ne_zero_of_mul h3

theorem upper_subsample {w : Weight ι} {L t : ℕ} (hw : Fixed w L) (ht : t ≤ L)
    (h : Upper w) : Upper (subsample w t) := by
  intro z hz
  have hp (x : ℂ) (hx : 0 ≤ x.im) : (poly w z).eval x ≠ 0 := by
    rw [eval_poly]
    exact h _ (fun i => add_pos_of_pos_of_nonneg (hz i) hx)
  have hn := lower_coeff (Nat.sub_le L t) (show (poly w z).coeff L ≠ 0 by
    rw [poly_top hw]; exact one_ne_zero) hp
  rw [extract hw ht] at hn
  exact right_ne_zero_of_mul hn

end Mimics.Stable
