module

public import Mimics.GoodTail

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


open Filter Topology
def radius (A : ℝ) (n : ℕ) := A * (1+n:ℝ) ^ (3/4:ℝ)
def gauge (K : ℝ) (n : ℕ) := K * (n:ℝ) ^ (3/4:ℝ)
def price (K : ℝ) := 48 * 8^4 / K^8
def bill (K : ℝ) (i : ℕ) := price K / (i+1:ℝ)^2

theorem margin {K : ℝ} (hk : 1 ≤ K) (n : ℕ) : gauge K n + 1 ≤ radius (2*K) n := by
  have h0 : 0 ≤ K := by linarith
  have h1 : (1:ℝ) ≤ (1+n:ℝ)^(3/4:ℝ) :=
    one_le_rpow (by simp) (by norm_num)
  have h2 : gauge K n ≤ radius K n := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (by linarith) (by norm_num)) h0
  unfold radius at *
  linarith [one_le_mul_of_one_le_of_one_le hk h1]

theorem gauge_eight (K : ℝ) (n : ℕ) :
    gauge K n ^ 8 = K^8 * (n:ℝ)^6 := by
  rw [gauge,mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  norm_num

theorem exp_price {K : ℝ} (hk : 0 < K) (i : ℕ) :
    2 * exp (-(gauge K (i+1)^2) / (8*((i+1:ℕ):ℝ))) ≤ bill K i := by
  let n := i+1
  have hn : (0:ℝ) < n := by unfold n; positivity
  let x := gauge K n ^ 2 / (8*(n:ℝ))
  have hx : 0 < x := by unfold x gauge; positivity
  have h4 := Real.pow_div_factorial_le_exp x hx.le 4
  have he : 2 * exp (-x) ≤ 48 / x^4 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num [Nat.factorial] at h4
    linarith
  rw [neg_div]
  apply he.trans
  have h : x^4 = K^8 * (n:ℝ)^2 / 8^4 := by
    unfold x
    rw [div_pow,← pow_mul,show 2*4=8 from rfl,gauge_eight]
    field_simp
  rw [h,bill,price]
  have hn' : (n:ℝ) = (i:ℝ)+1 := by simp [n]
  rw [← hn']
  exact le_of_eq (by field_simp)

theorem bill_sum {K : ℝ} (hk : 0 < K) (M : ℕ) :
    ∑ i ∈ range M, bill K i ≤ 2*price K := by
  have hp : 0 < price K := by unfold price; positivity
  have h (i : ℕ) :
      bill K i ≤ 2*price K/(i+1:ℝ) - 2*price K/(i+1+1:ℝ) := by
    unfold bill
    field_simp
    nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) i)]
  have hu : ∑ i ∈ range M, bill K i ≤ 2*price K - 2*price K/(M+1:ℝ) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith [h m]
  exact hu.trans (sub_le_self _ (by positivity))

theorem choose_K {δ : ℝ} (hd : 0 < δ) :
    ∃ K, 1 ≤ K ∧ 8 * price K ≤ δ/2 := by
  have ht : Tendsto price atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).const_div_atTop _
  exact ((eventually_ge_atTop (1:ℝ)).and ((ht.const_mul 8).eventually
    (ge_mem_nhds (by linarith : (8:ℝ)*0 < δ/2)))).exists

end Mimics.Quad
