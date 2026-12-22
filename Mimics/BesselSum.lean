module

public import Mimics.BesselRows
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {z : ℤ → E} {C : ℝ}

theorem bessel_finite (hc : 0 ≤ C)
    (h : ∀ i j, ‖⟪z i,z j⟫_ℂ‖ ≤ C * Tail.weight (i-j)) (x : E) (s : Finset ℤ) :
    ∑ i ∈ s, ‖⟪z i,x⟫_ℂ‖^2 ≤ C * weightMass * ‖x‖^2 := by
  let a (i) := ⟪z i,x⟫_ℂ
  let S := ∑ i ∈ s, ‖a i‖^2
  let y := ∑ i ∈ s, a i • z i
  have hS : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have he : ⟪y,x⟫_ℂ = (S:ℂ) := by
    rw [show y = ∑ i ∈ s,a i • z i from rfl,sum_inner]
    unfold S
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,mul_comm]
    exact (Complex.mul_conj (a i)).trans (by rw [Complex.normSq_eq_norm_sq])
  have h1 : S ≤ ‖y‖ * ‖x‖ := by
    have h0 := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS] at h0
  have hs : S * S ≤ S * (C * weightMass * ‖x‖^2) := by
    rw [← sq,← mul_assoc]
    refine (pow_le_pow_left₀ hS h1 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (synthesis s hc h a) (sq_nonneg _)
  rcases hS.eq_or_lt with h0|hp
  · change S ≤ _
    rw [← h0]
    exact mul_nonneg (mul_nonneg hc (tsum_nonneg Tail.weight_nn)) (sq_nonneg _)
  exact le_of_mul_le_mul_left hs hp

theorem bessel (hc : 0 ≤ C)
    (h : ∀ i j, ‖⟪z i,z j⟫_ℂ‖ ≤ C * Tail.weight (i-j)) (x : E) :
    Summable (fun i => ‖⟪z i,x⟫_ℂ‖^2) ∧
    ∑' i, ‖⟪z i,x⟫_ℂ‖^2 ≤ C * weightMass * ‖x‖^2 := by
  have ht := summable_of_sum_le (fun _ => sq_nonneg _) (bessel_finite hc h x)
  exact ⟨ht,ht.tsum_le_of_sum_le (bessel_finite hc h x)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H F : Ω → ℂ} {Z : ℤ → Ω → ℂ}

theorem mul_integral (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    ⟪hF.star.toLp (star F),hH.toLp H⟫_ℂ = ∫ ω, H ω * F ω ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.star.coeFn_toLp,hH.coeFn_toLp] with x h1 h2
  rw [h1,h2,RCLike.inner_apply']
  simp [mul_comm]

theorem norm_integral (hH : MemLp H 2 μ) :
    ‖hH.toLp H‖^2 = ∫ ω, ‖H ω‖^2 ∂μ := by
  apply Complex.ofReal_injective
  have ht : ⟪hH.toLp H,hH.toLp H⟫_ℂ = (‖hH.toLp H‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← ht,MeasureTheory.L2.inner_def,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hH.coeFn_toLp] with x hx
  rw [hx,Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

theorem bessel_integral (hc : 0 ≤ C) (hZ : ∀ i, MemLp (Z i) 2 μ)
    (h : ∀ i j, ‖∫ ω, Z i ω * conj (Z j ω) ∂μ‖ ≤ C * Tail.weight (i-j))
    (hH : MemLp H 2 μ) :
    Summable (fun i => ‖∫ ω, H ω * Z i ω ∂μ‖^2) ∧
    ∑' i, ‖∫ ω, H ω * Z i ω ∂μ‖^2 ≤ C * weightMass * ∫ ω, ‖H ω‖^2 ∂μ := by
  let v := fun i => (hZ i).star.toLp (star (Z i))
  have hv (i j) : ‖⟪v i,v j⟫_ℂ‖ ≤ C * Tail.weight (i-j) := by
    unfold v
    rw [mul_integral (hZ i) (hZ j).star]
    simpa only [Pi.star_apply,Complex.star_def,mul_comm] using h i j
  have he := bessel hc hv (hH.toLp H)
  simp only [v,mul_integral (hZ _) hH,norm_integral hH] at he
  exact he

end Mimics.Alignment
