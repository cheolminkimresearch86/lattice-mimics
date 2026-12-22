module

public import Mimics.HoleIntegral

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole

def cost (T : ℝ) (c : ℕ → ℂ) (r : ℕ) :=
  max (-(c r).re) 0 * T^r / (r.factorial : ℝ)

theorem cost_nn {T : ℝ} (ht : 0 ≤ T) (c : ℕ → ℂ) (r : ℕ) : 0 ≤ cost T c r := by
  unfold cost
  exact div_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg ht r)) (by positivity)

theorem cost_bound {T M : ℝ} (ht : 0 ≤ T) {c : ℕ → ℂ} (h : ∀ r, ‖c r‖ ≤ M^r) (r : ℕ) :
    ‖cost T c r‖ ≤ (M*T)^r / (r.factorial : ℝ) := by
  rw [Real.norm_of_nonneg (cost_nn ht c r),cost,mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le
    ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h r)))
    ((norm_nonneg _).trans (h r))) (pow_nonneg ht _)) (by positivity)

theorem cost_limit {ι : Type} {l : Filter ι} {T M : ℝ} (ht : 0 ≤ T) {c : ι → ℕ → ℂ}
    {d : ℕ → ℂ} (h : ∀ s r, ‖c s r‖ ≤ M^r) (hc : ∀ r, Tendsto (fun s => c s r) l (𝓝 (d r)))
    (hd : ∀ r, 0 ≤ (d r).re) :
    Tendsto (fun s => ∑' r, cost T (c s) r) l (𝓝 0) := by
  have hz : (∑' _ : ℕ, (0:ℝ)) = 0 := tsum_zero
  rw [← hz]
  apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (M*T)) _
    (Eventually.of_forall fun s r => cost_bound ht (h s) r)
  intro r
  have hr := (Complex.continuous_re.tendsto _).comp (hc r)
  have hw := ((hr.neg.max (tendsto_const_nhds (x := (0:ℝ)))).mul_const (T^r)).div_const (r.factorial:ℝ)
  simpa only [Function.comp_apply,cost,max_eq_right (neg_nonpos.mpr (hd r)),zero_mul,zero_div] using hw


theorem positive_series {T M t : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) {c : ℕ → ℂ}
    (h : ∀ r, ‖c r‖ ≤ M^r) (hz : c 0 = 1) (hs : (∑' r, cost T c r) < 1) (n : ℕ) :
    (∑ r ∈ range (n+1), (c r / (r.factorial:ℂ)) * (t:ℂ)^r) ≠ 0 := by
  have hT := ht.trans hu
  have hh : Summable (cost T c) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (M*T)) (cost_bound hT h)
  have he : (∑ r ∈ range (n+1),cost T c r) < 1 :=
    (hh.sum_le_tsum _ (fun i _ => cost_nn hT c i)).trans_lt hs
  have hp : 1 ≤ (∑ r ∈ range (n+1), cost T c r) +
      (∑ r ∈ range (n+1), (c r / (r.factorial:ℂ)) * (t:ℂ)^r).re := by
    rw [Complex.re_sum,← sum_add_distrib]
    refine (single_le_sum (f := fun r => cost T c r + (c r / (r.factorial:ℂ) * (t:ℂ)^r).re)
      ?_ (mem_range.mpr (Nat.zero_lt_succ n))).trans' ?_
    · intro i _
      rw [← Complex.ofReal_pow,← Complex.ofReal_natCast, Complex.mul_re,
        Complex.div_ofReal_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        div_mul_eq_mul_div,cost,← add_div]
      have hl := mul_le_mul (le_max_left (-(c i).re) 0) (pow_le_pow_left₀ ht hu i)
        (pow_nonneg ht _) (le_max_right _ _)
      apply div_nonneg _ (by positivity)
      linarith
    · norm_num [hz,cost]
  intro bad
  rw [bad,Complex.zero_re,add_zero] at hp
  exact he.not_ge hp

end Mimics.Hole
