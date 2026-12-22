module

public import Mimics.SeparationSum

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {α : Type} [Fintype α] {v : α → ℝ} {N : ℕ} {H : ℝ}
def cutProbability (H : ℝ) := exp (-4*H^2)/12
def risks (N : ℕ) (R : ℕ → α → ℝ) (x : α) := ∑ i ∈ range (N+1), R i x
theorem risk_second (hH : 1 ≤ H) (R : ℕ → α → ℝ)
    (h : ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
      E v (fun x => R i x * R j x) ≤ exp (2*H^2)*weight N (span (N+i) (N+j))) :
    E v (fun x => risks N R x ^ 2) ≤ 3*((N:ℝ)+1)^2*exp (4*H^2) := by
  have he (x : α) : risks N R x^2 =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), R i x*R j x := by
    rw [sq,risks,sum_mul];simp_rw [mul_sum]
  simp_rw [he]
  rw [sumE v _ (fun i x => ∑ j ∈ range (N+1), R i x*R j x)]
  apply le_trans _ (mixed_budget hH N)
  apply sum_le_sum
  intro i hi
  rw [sumE v _ (fun j x => R i x*R j x)]
  exact sum_le_sum (h i hi)
theorem risk_first (R : ℕ → α → ℝ) (F : α → Prop)
    (h : ∀ i ∈ range (N+1), 1/2 ≤ E v (fun x => R i x * ind (F x))) :
    ((N:ℝ)+1)/2 ≤ E v (fun x => risks N R x * ind (F x)) := by
  simp_rw [risks,sum_mul]
  rw [sumE v _ (fun i x => R i x * ind (F x))]
  refine le_trans ?_ (sum_le_sum h)
  simp only [sum_const,card_range,nsmul_eq_mul];push_cast;exact le_of_eq (by ring)
theorem risk_Cauchy (hv : Law v) (B : ℝ) (F : α → Prop) (r : α → ℝ) :
    2*B*E v (fun x => r x * ind (F x)) - B^2*Pr v F ≤ E v (fun x => r x ^ 2) := by
  change _ - B^2*E v (fun x => ind (F x)) ≤ _
  rw [← mulE,← mulE,← subE]
  apply monoE hv
  intro x
  by_cases h : F x
  · simp only [ind,h,↓reduceIte];nlinarith [sq_nonneg (B-r x)]
  · simp [ind,h,sq_nonneg]
theorem average_risk (hv : Law v) (hH : 1 ≤ H) (R : ℕ → α → ℝ) (F : α → Prop)
    (hf : ∀ i ∈ range (N+1), 1/2 ≤ E v (fun x => R i x * ind (F x)))
    (hs : ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
      E v (fun x => R i x * R j x) ≤ exp (2*H^2)*weight N (span (N+i) (N+j))) :
    cutProbability H ≤ Pr v F := by
  let a := (N:ℝ)+1
  let b := exp (4*H^2)
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := exp_pos _
  have h1 := risk_first R F hf
  have h2 := (risk_Cauchy hv (6*a*b) F (risks N R)).trans (risk_second hH R hs)
  have h3 : a/2 ≤ E v (fun x => risks N R x * ind (F x)) := h1
  change _ ≤ 3*a^2*b at h2
  have h4 : 1 ≤ Pr v F * (b*12) := by
    apply le_of_mul_le_mul_left _ (show 0 < a^2*b by positivity)
    linarith only [h2,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(6*a*b) by positivity)]
  rw [cutProbability,neg_mul,exp_neg,← one_div,div_div] 
  exact (div_le_iff₀ (by positivity)).mpr h4

end Mimics.Cuts
