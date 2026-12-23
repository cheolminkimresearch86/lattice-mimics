module
public import Revision.Expansion
public import Mimics.ShellTail
@[expose] public section
noncomputable section
open Real Filter Topology
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1100000
variable {R γ x N k : ℝ}

theorem exterior_unit (hγ : 0 ≤ γ) (hx : R^2 ≤ x^2) :
    |limit R γ x| ≤ 1 := by rw [exterior hγ hx];exact abs_cos_le_one _

theorem inner_distance (hN : 0 ≤ N) (hk : √N ≤ k) (hx : |x| ≤ N) :
    N^((3:ℝ)/4) ≤ √((N+k)^2-x^2) := by
  have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hx'
  have he : (N^((3:ℝ)/4))^2 = N * √N := by
    rw [←rpow_mul_natCast hN,sqrt_eq_rpow,
      show 3/4*((2:ℕ):ℝ) = 1+1/2 by norm_num,rpow_add' hN (by norm_num),rpow_one]
  apply le_sqrt_of_sq_le
  rw [he]
  nlinarith [sq_nonneg k,mul_le_mul_of_nonneg_left hk hN,mul_nonneg hN (sqrt_nonneg N)]

theorem window_gain (hN : 0 ≤ N) (hk : √N ≤ k) (hγ : 0 ≤ γ) (hx : |x| ≤ N) :
    (1/4)*exp (2*γ*N^((3:ℝ)/4)) ≤ limit (N+k) γ x ^ 2 := by
  have hu := inner_distance hN hk hx
  have hh : x^2 ≤ (N+k)^2 := by
    have hk' := le_trans (sqrt_nonneg _) hk
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x)
      (hx.trans (le_add_of_nonneg_right hk')) 2
  rw [interior hγ hh,cosh_eq, mul_assoc, two_mul, exp_add]
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hγ)
  have hp := exp_pos (-(γ*√((N+k)^2-x^2)))
  have hv := pow_le_pow_left₀ (exp_pos _).le (he.trans (le_add_of_nonneg_right hp.le)) 2
  linarith only [hv]

/-- Any scale at most N^7 has the explicit N^(-19) exterior charge of M1531. -/
theorem exterior_series {T : ℝ} (hN : 1 ≤ N) (ht : 0 < T) (hu : T ≤ N^7) :
    let f := fun e : ℤ => 1/N^40 / (1 + |(e:ℝ)|/T)^6 * (1+|(e:ℝ)|+2*N)^2
    Summable f ∧ ∑' e, f e ≤ 27/N^19 := by
  intro f
  have hn : 0 < N := by linarith
  obtain ⟨hs,hb⟩ := q_bound hN
  have hp (e) : 0 ≤ f e := by unfold f;positivity
  have he (e) : f e ≤ Pattern.exterior N e := by
    unfold f Pattern.exterior Pattern.envelope
    gcongr
  have hh := Summable.of_nonneg_of_le hp he hs
  exact ⟨hh,(hh.tsum_le_tsum he hs).trans hb⟩

/-- S7. Combine the two finite-product bounds and the taper bounds at a target
and an exterior site. A bounds the individual log errors. -/
theorem tail_ratio {i j A C c : ℝ} {P Φ : ℝ → ℝ}
    (hN : 0 ≤ N) (hk : √N ≤ k) (hγ : 0 ≤ γ) (hi : |i| ≤ N) (hj : (N+k)^2 ≤ j^2)
    (hp : exp (-A) ≤ P i) (hq : P j ≤ exp A) (hq0 : 0 ≤ P j)
    (hc : 0 < c) (hu : c ≤ Φ i) (hv : Φ j ≤ C/(1+|j|/(N+k))^6) (hv0 : 0 ≤ Φ j) :
    let F := fun x => P x * limit (N+k) γ x ^ 2 * Φ x
    F j / F i ≤ (4*C/c) * exp (2*A-2*γ*N^((3:ℝ)/4)) / (1+|j|/(N+k))^6 := by
  let y := 2*γ*N^((3:ℝ)/4)
  have h1 : exp (-A) * ((1/4)*exp y) * c ≤ P i * limit (N+k) γ i ^ 2 * Φ i :=
    mul_le_mul (mul_le_mul hp (window_gain hN hk hγ hi) (by positivity)
      ((exp_pos _).le.trans hp)) hu hc.le (mul_nonneg ((exp_pos _).le.trans hp) (sq_nonneg _))
  have hj' : limit (N+k) γ j ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (exterior_unit hγ hj) 2
  have h2 := mul_le_mul (mul_le_mul hq hj' (sq_nonneg _) (exp_pos _).le)
    hv hv0 (by positivity)
  have h0 : 0 ≤ P j * limit (N+k) γ j ^ 2 * Φ j := by positivity
  refine (div_le_div₀ (h0.trans h2) h2 (by positivity) h1).trans_eq ?_
  rw [exp_sub,exp_neg,show 2*A=A+A by ring,exp_add]
  unfold y
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem width_margin {b α e : ℝ} (h : e + 1/R < α-b-γ/π) :
    1/R + (b+e) + γ/π < α := by linarith
end Mimics.Pattern.FixedRadius
