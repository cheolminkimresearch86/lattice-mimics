module
public import Revision.Eighth
public import Mimics.AverageRisk
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 900000
variable {N i k : ℕ} {H : ℝ}

theorem eighth_nn (N k : ℕ) : 0 ≤ eighth N k :=
  rpow_nonneg (zero_le_one.trans (sepRatio_one _ _)) _

def primitiveE (N k : ℕ) : ℝ := (k:ℝ) * ((N:ℝ)/k)^((1:ℝ)/8)

theorem eighth_step (hk : k<N) :
    7/8*eighth N k ≤ primitiveE N (k+1) - primitiveE N k := by
  have h : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
  have he : eighth N k = ((N:ℝ)/(k+1:ℝ))^((1:ℝ)/8) := by
    rw [eighth,sepRatio,max_eq_right ((one_le_div (by positivity)).mpr h)]
  have hw := eighth_nn N k
  unfold primitiveE
  push_cast
  rw [← he]
  by_cases hz : k=0
  · subst k
    simp only [Nat.cast_zero,zero_add,one_mul,zero_mul,sub_zero]
    linarith
  have hp : 0 < (k:ℝ) := by positivity
  have hm := geom_mean_le_arith_mean2_weighted (p₁:=((k:ℝ)+1)/k) (p₂:=1)
    (w₁:=1/8) (w₂:=7/8) (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num)
  rw [one_rpow,mul_one,mul_one] at hm
  have ht := mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le hw)
  have hr : (N:ℝ)/k = (N:ℝ)/((k:ℝ)+1)*(((k:ℝ)+1)/k) := by field_simp
  rw [hr,Real.mul_rpow (by positivity) (by positivity),← he]
  have ha : (k:ℝ)*eighth N k*(1/8*(((k:ℝ)+1)/k)+7/8) =
      ((k:ℝ)+1/8)*eighth N k := by field_simp; ring
  rw [ha] at ht
  linarith

theorem eighth_integral (N : ℕ) (k : ℕ) (hk : k≤N) :
    7/8*∑ j ∈ range k, eighth N j ≤ primitiveE N k := by
  induction k with
  | zero => simp [primitiveE]
  | succ k ih =>
    rw [sum_range_succ,mul_add]
    linarith [ih (by omega),eighth_step (N:=N) (k:=k) hk]

theorem sum_eighth_exact (N : ℕ) :
    ∑ j ∈ range (N+1), eighth N j ≤ 8/7*(N:ℝ)+1 := by
  have he : eighth N N = 1 := by
    rw [eighth,sepRatio,max_eq_left ((div_le_one (by positivity)).mpr (by linarith)),one_rpow]
  have hp : primitiveE N N = N := by
    by_cases h : N=0
    · simp [primitiveE,h]
    rw [primitiveE,div_self (by positivity),one_rpow,mul_one]
  rw [sum_range_succ,he]
  linarith [eighth_integral N N le_rfl]
theorem sum_eighth (N : ℕ) :
    ∑ j ∈ range (N+1), eighth N j ≤ 8/7*((N:ℝ)+1) := by
  linarith [sum_eighth_exact N]
theorem span_sum_eighth (hi : i ∈ range (N+1)) :
    ∑ j ∈ range (N+1), eighth N (span (N+i) (N+j)) ≤ 16/7*((N:ℝ)+1) := by
  let f := fun j => span (N+i) (N+j)
  have hx := mem_range.mp hi
  have aux (S : Finset ℕ) (hs : S ⊆ range (N+1)) (hinj : Set.InjOn f S) :
      ∑ j ∈ S, eighth N (f j) ≤ 8/7*((N:ℝ)+1) := by
    rw [← sum_image hinj]
    have hsub : S.image f ⊆ range (N+1) := by
      intro d hd;obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      have := mem_range.mp (hs hj);rw [mem_range];unfold f span;omega
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => eighth_nn _ _)).trans (sum_eighth _)
  rw [← sum_filter_add_sum_filter_not (range (N+1)) (fun j => j ≤ i)]
  have h1 := aux _ (filter_subset (fun j => j ≤ i) (range (N+1))) (by
    intro j hj k hk he
    have hj' := (mem_filter.mp hj).2;have hk' := (mem_filter.mp hk).2
    unfold f span at he;omega)
  have h2 := aux _ (filter_subset (fun j => ¬ j ≤ i) (range (N+1))) (by
    intro j hj k hk he
    have hj' := (mem_filter.mp hj).2;have hk' := (mem_filter.mp hk).2
    unfold f span at he;omega)
  exact (add_le_add h1 h2).trans (by linarith)

theorem eighth_budget (H : ℝ) (N : ℕ) :
    ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
       exp (4*H^2)*eighth N (span (N+i) (N+j)) ≤
    16/7*((N:ℝ)+1)^2*exp (4*H^2) := by
  simp_rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => span_sum_eighth (N:=N) hi)) (exp_pos _).le)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)
open scoped Classical
variable {α : Type} [Fintype α] {v : α → ℝ} {N : ℕ} {H : ℝ}
theorem risk_second_eighth (R : ℕ → α → ℝ)
    (h : ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
      E v (fun x => R i x * R j x) ≤ exp (4*H^2)*eighth N (span (N+i) (N+j))) :
    E v (fun x => risks N R x ^ 2) ≤ 16/7*((N:ℝ)+1)^2*exp (4*H^2) := by
  have he (x : α) : risks N R x^2 =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), R i x*R j x := by
    rw [sq,risks,sum_mul];simp_rw [mul_sum]
  simp_rw [he]
  rw [sumE v _ (fun i x => ∑ j ∈ range (N+1), R i x*R j x)]
  apply le_trans _ (eighth_budget H N)
  apply sum_le_sum
  intro i hi
  rw [sumE v _ (fun j x => R i x*R j x)]
  exact sum_le_sum (h i hi)

theorem averaged_eighth (R : ℕ → α → ℝ)
    (h : ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
      E v (fun x => R i x * R j x) ≤ exp (4*H^2)*eighth N (span (N+i) (N+j))) :
    E v (fun x => (risks N R x / ((N:ℝ)+1)) ^ 2) ≤ 16/7*exp (4*H^2) ∧
    16/7*exp (4*H^2) ≤ 3*exp (4*H^2) := by
  constructor
  · simp_rw [div_pow,div_eq_inv_mul]
    rw [mulE,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    linarith only [risk_second_eighth R h]
  · linarith [exp_pos (4*H^2)]

theorem average_risk_eighth (hv : Law v) (_hH : 1 ≤ H) (R : ℕ → α → ℝ) (F : α → Prop)
    (hf : ∀ i ∈ range (N+1), 1/2 ≤ E v (fun x => R i x * ind (F x)))
    (hs : ∀ i ∈ range (N+1), ∀ j ∈ range (N+1),
      E v (fun x => R i x * R j x) ≤ exp (4*H^2)*eighth N (span (N+i) (N+j))) :
    cutProbability H ≤ Pr v F := by
  let a := (N:ℝ)+1
  let b := exp (4*H^2)
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := exp_pos _
  have h1 := risk_first R F hf
  have h2 := (risk_Cauchy hv (6*a*b) F (risks N R)).trans (risk_second_eighth R hs)
  have h3 : a/2 ≤ E v (fun x => risks N R x * ind (F x)) := h1
  change _ ≤ 16/7*a^2*b at h2
  have h2 := h2.trans (show 16/7*a^2*b ≤ 3*a^2*b by nlinarith [show 0 ≤ a^2*b by positivity])
  have h4 : 1 ≤ Pr v F * (b*12) := by
    apply le_of_mul_le_mul_left _ (show 0 < a^2*b by positivity)
    linarith only [h2,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(6*a*b) by positivity)]
  rw [cutProbability,neg_mul,exp_neg,← one_div,div_div] 
  exact (div_le_iff₀ (by positivity)).mpr h4

end Mimics.Cuts
