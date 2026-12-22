module

public import Mimics.Pinning
public import Mimics.PatternMass
public import Mimics.SwitchKernel

@[expose] public section
noncomputable section
namespace Mimics.Transport
open Finset
open Matrix Mimics.Cover
open scoped Matrix ComplexConjugate ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem pivot_mul (hk : K * K = K) (i : ι) (a b : ι) :
    (pivot K i (K i i) * K) a b = pivot K i (K i i) a b := by
  have he (x : ι) : (∑ j, K x j * K j b) = K x b := by
    rw [← Matrix.mul_apply,hk]
  simp only [Matrix.mul_apply,pivot,of_apply,sub_mul,sum_sub_distrib,he]
  rw [show (∑ j, K a i * (K i i)⁻¹ * K i j * K j b) =
       K a i * (K i i)⁻¹ * ∑ j, K i j * K j b by
      rw [mul_sum];exact sum_congr rfl fun _ _ => mul_assoc _ _ _,he]

omit [DecidableEq ι] in
theorem pivot_sq (hk : K * K = K) {i : ι} (hi : K i i ≠ 0) :
    pivot K i (K i i) * pivot K i (K i i) = pivot K i (K i i) := by
  let P := pivot K i (K i i)
  have he (a b) : ∑ j, P a j * K j b = P a b := pivot_mul hk i a b
  have hz (a) : P a i = 0 := by simp [P,pivot,hi]
  change P * _ = P
  ext a b
  rw [Matrix.mul_apply]
  change ∑ j, P a j * (K j b - K j i * (K i i)⁻¹ * K i b) = P a b
  simp_rw [mul_sub,← mul_assoc]
  rw [sum_sub_distrib,← sum_mul,← sum_mul,he,he,hz,zero_mul,zero_mul,sub_zero]

omit [DecidableEq ι] in
theorem pivot_zero (hh : K.IsHermitian) (hk : K * K = K) (ht : K.trace = 1)
    {i : ι} (hi : K i i ≠ 0) : pivot K i (K i i) = 0 := by
  let P := pivot K i (K i i)
  have hp : P.IsHermitian := pivot_herm hh (hh.apply i i) i
  have he : P * Pᴴ = P := by rw [hp.eq];exact pivot_sq hk hi
  have hps := posSemidef_self_mul_conjTranspose P
  rw [he] at hps
  apply hps.trace_eq_zero_iff.mp
  have hd : ∑ j, K j i * (K i i)⁻¹ * K i j = 1 := by
    calc
      _ = (∑ j, K i j * K j i) * (K i i)⁻¹ := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [← Matrix.mul_apply,hk,mul_inv_cancel₀ hi]
  change ∑ j, (K j j - K j i * (K i i)⁻¹ * K i j) = (0:ℂ)
  rw [sum_sub_distrib,hd]
  exact sub_eq_zero.mpr ht

omit [DecidableEq ι] in
theorem rank_one (hh : K.IsHermitian) (hk : K * K = K) (ht : K.trace = 1) :
    ∃ v : ι → ℂ, ∀ a b, K a b = v a * conj (v b) := by
  have hex : ∃ i, K i i ≠ 0 := by
    by_contra! hn
    have : K.trace = 0 := sum_eq_zero fun i _ => hn i
    exact zero_ne_one (this.symm.trans ht)
  obtain ⟨i,hi⟩ := hex
  have hp := posSemidef_self_mul_conjTranspose K
  rw [hh.eq,hk] at hp
  have h0 : 0 ≤ (K i i).re := (show 0 ≤ K i i from hp.diag_nonneg).1
  have he : (↑(K i i).re : ℂ) = K i i := Complex.conj_eq_iff_re.mp (hh.apply _ _)
  let r := Real.sqrt (K i i).re
  have hr : (r:ℂ) * (r:ℂ) = K i i := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt h0,he]
  refine ⟨fun a => K a i / r,fun a b => ?_⟩
  have hs : K a b - K a i * (K i i)⁻¹ * K i b = 0 :=
    congrArg (fun A : Matrix ι ι ℂ => A a b) (pivot_zero hh hk ht hi)
  have hc : conj (K b i) = K i b := hh.apply i b
  rw [map_div₀,hc,Complex.conj_ofReal,div_mul_div_comm,hr,sub_eq_zero.mp hs]
  ring

end Mimics.Transport
