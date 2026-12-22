module

public import Mimics.StrictScale

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}

variable {t : ℕ}

def tailCost : ℝ := 8*(9:ℕ).factorial*32^9

theorem exp_tail {x M : ℝ} (hx : 0 < x) (hp : 0 < M) (hm : M ≤ 4*x^16) :
    M * (2 * Real.exp (-(x^9)^2 / (8*M))) ≤ tailCost/x^2 := by
  have he : x^2/32 ≤ (x^9)^2/(8*M) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg x)]
  have h1 := (Real.pow_div_factorial_le_exp _ (show 0 ≤ x^2/32 by positivity) 9).trans
    (Real.exp_le_exp.mpr he)
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  apply (mul_le_mul hm (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1)
    (by positivity) (by positivity)).trans
  unfold tailCost
  field_simp
  norm_num

theorem mask_tail {p n : ℝ} (h : 1 ≤ p) (hn : n ≤ p^16)
    (K : Mask a B) :
    (2*n+1+(2*(n+p^8)+1))*(K.price / (p^8)^6) ≤ (8*K.price) / p^2 := by
  have hp : 0 < p := by linarith
  have h0 := K.price_nn
  have he : 2*n+1+(2*(n+p^8)+1) ≤ 8*p^16 := by
    linarith [pow_le_pow_right₀ h (show 8 ≤ 16 by decide),one_le_pow₀ h (n:=16)]
  apply (mul_le_mul_of_nonneg_right he (show 0 ≤ K.price / (p^8)^6 by positivity)).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h (n:=30)) h0]

theorem high_bound (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (K : Mask a B) (hμ : Fair μ) (ht : 2 ≤ t) :
    (retained P μ (K.profile (cutN t))).real (patterns (targets P t))ᶜ ≤
      (8*K.price+tailCost) / (t:ℝ)^2 := by
  have ht0 : 0 < t := by omega
  have hn : innerN t ≤ radius t := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have he := failure_bound ha hp K hμ hn (by positivity : 0 < (t:ℝ)^9)
    (tol_large ht) (show 0 < guard t from pow_pos ht0 _)
  rw [scale_id ht] at he
  apply he.trans
  rw [add_div]
  apply add_le_add
  · rw [guard,Nat.cast_pow]
    exact mask_tail (by exact_mod_cast (by omega : 1 ≤ t))
      (by exact_mod_cast (show innerN t ≤ t^16 from Nat.sub_le _ _)) K
  · have h : 0 < radius t := by unfold radius length;positivity
    exact exp_tail (by positivity) (by positivity) (radius_cast t)

theorem high_probability (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (K : Mask a B) (hμ : Fair μ) :
    Tendsto (fun t => (retained P μ (K.profile (cutN t))).real (patterns (targets P t))ᶜ)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_div_atTop _)
    (Eventually.of_forall fun _ => measureReal_nonneg)
    ((eventually_ge_atTop 2).mono fun t ht => high_bound ha hp K hμ ht)

end Mimics.Pattern
