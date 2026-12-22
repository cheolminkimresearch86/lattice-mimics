module

public import Mimics.Exponential

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Real
variable {s : Family ι} {w f : Weight ι} {c : ι → ℝ} {ok : Family ι → Prop}

def outside (s : Family ι) (f : Weight ι) (m u : ℝ) :=
  s.filter (fun t => u < |f t-m|)

omit [DecidableEq ι] in
theorem two_exp (hw : ∀ t, 0 ≤ w t) (s : Family ι) (f : Weight ι) (m u : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    mass w (outside s f m u) * exp (t*u) ≤
    expVal w s f t * exp (-(t*m)) + expVal w s f (-t) * exp (t*m) := by
  unfold mass outside expVal val
  rw [sum_filter,sum_mul,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc,mul_assoc (w x) (exp _),← exp_add,← exp_add,← mul_add]
  split
  next h =>
    refine mul_le_mul_of_nonneg_left ?_ (hw _)
    rcases lt_abs.mp h with h|h
    · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left h.le ht]
    · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
      linarith [mul_le_mul_of_nonneg_left h.le ht]
  next =>
    rw [zero_mul]
    exact mul_nonneg (hw _) (add_nonneg (exp_pos _).le (exp_pos _).le)

omit [DecidableEq ι] in
theorem chernoff {v m u : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hb : ∀ t, expVal w s f t ≤ mass w s * exp (t*m + t^2*v/2))
    (hv : 0 < v) (hu : 0 < u) :
    mass w (outside s f m u) ≤ mass w s * (2 * exp (-(u^2)/(2*v))) := by
  let t := u/v
  have h := (two_exp hw s f m u (t := t) (div_pos hu hv).le).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hb t) (exp_pos _).le)
      (mul_le_mul_of_nonneg_right (hb (-t)) (exp_pos _).le))
  have e1 : t*m + t^2*v/2 + -(t*m) = -(u^2)/(2*v) + t*u := by
    unfold t
    field_simp
    ring
  have e2 : -t*m + (-t)^2*v/2 + t*m = -(u^2)/(2*v) + t*u := by
    rw [← e1]
    ring
  rw [mul_assoc,mul_assoc (mass w s),← exp_add,← exp_add,e1,e2,exp_add] at h
  apply (mul_le_mul_iff_left₀ (exp_pos (t*u))).mp
  linarith

theorem tree_tail (hw : ∀ t, 0 ≤ w t) (h : RangeTree w ok c f) (hs : ok s)
    (hm : 0 < mass w s) (T : Finset ι) (ht : ∀ j, Varies w s j → j ∈ T)
    (hv : 0 < ∑ j ∈ T, c j^2) {u : ℝ} (hu : 0 < u) :
    mass w (outside s f (avg w s f) u) ≤
      mass w s * (2 * exp (-(u^2)/(2*∑ j ∈ T, c j^2))) :=
  chernoff hw (fun t => tree_exp hw h hs hm t T ht) hv hu

theorem fixed_tail [Fintype ι] {r : ℕ} (hw : ∀ t, 0 ≤ w t) (hp : ClosedPairs w ok)
    (hs : ok s) (hr : ∀ t ∈ s, t.card = r) (hm : 0 < mass w s) (hf : Osc c f)
    (hv : 0 < ∑ j, c j^2) {u : ℝ} (hu : 0 < u) :
    mass w (outside s f (avg w s f) u) ≤
      mass w s * (2 * exp (-(u^2)/(2*∑ j, c j^2))) :=
  chernoff hw (fixed_mgf hw hp hs hr hm hf) hv hu

theorem zero_variance [Fintype ι] (hf : Osc c f) (hv : ∑ j, c j^2 = 0) (x : Finset ι) :
    f x = f ∅ := by
  have hc (j : ι) : c j = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hv j (mem_univ _)
    exact sq_eq_zero_iff.mp h
  induction x using Finset.induction_on with
  | empty => rfl
  | @insert j t hj ih =>
    have h := hf t j hj
    rw [hc,abs_nonpos_iff,sub_eq_zero] at h
    exact h.trans ih

end Mimics.Cover
