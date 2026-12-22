module

public import Mimics.ExteriorFamily
public import Mimics.SimpleProduct

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}

variable {a θ B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}

theorem small_exp {x : ℝ} (hn : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp x - 1 ≤ 2*x := by
  have hu : 0 < 1-x := by linarith
  rw [sub_le_iff_le_add]
  apply (Real.exp_bound_div_one_sub_of_interval hn (by linarith)).trans
  rw [div_le_iff₀ hu]
  nlinarith

theorem reference_error [IsProbabilityMeasure P] (hp : ∀ᵐ N ∂P, ∀ j, N j ≤ 1)
    (hm : BoundedMeans P) (hμ : Fair μ) (hc : ProbCut χ)
    (hs : ∀ S ∈ A, Separator W (fun i => g i / χ i) S (u S))
    (hi : ∀ S ∈ A, Integrable (loss S (u S)) (retained P μ χ))
    (hn : ∀ i, 0 ≤ g i) (hg : Summable g) (hq : W.card * (∑' i, g i) ≤ 1/2) :
    ∑ S ∈ A, errorMass (retained P μ χ) S (u S) ≤
      4 * (W.card:ℝ)^2 * ∑' i, g i := by
  let m : ℝ := W.card
  let f (i : ℤ) := m * (g i / χ i)
  have h0 : 0 ≤ m := Nat.cast_nonneg _
  have hx : (fun i => χ i * f i) = (fun i => m * g i) := by
    funext i
    unfold f
    rw [mul_left_comm,mul_div_cancel₀ _ (hc.pos _).ne']
  obtain ⟨hd,he⟩ := binary_series hp (fun i => mul_nonneg h0 (hn i)) (hg.mul_left m)
  rw [←hx] at hd
  obtain ⟨ht,ht'⟩ := tally_mean (U:=f) hm hμ hc hd
  rw [hx] at ht'
  rw [tsum_mul_left] at he
  have ha := (output_meas χ).aemeasurable (μ:=ensemble P μ)
  have hi' : ∀ S ∈ A, Integrable (fun w => loss S (u S) (output χ w)) (ensemble P μ) :=
    fun S h => (integrable_map_measure (hi S h).1 ha).mp (hi S h)
  have h1 : ∀ᵐ w ∂ensemble P μ, ∑ S ∈ A, loss S (u S) (output χ w) ≤
      2*m*(tally χ f w - 1) := by
    filter_upwards [simple_cut hp μ χ] with w hw
    have hh := family_charge hs (fun i => div_nonneg (hn i) (hc.pos i).le)
      ((cut χ w).image Prod.fst)
    rw [image_val_of_injOn hw,prod_image hw] at hh
    rw [tally,(item_sum _ _ _).tsum_eq]
    exact hh
  have h2 := integral_mono_ae (integrable_finsetSum _ hi')
    ((ht.sub (integrable_const 1)).const_mul (2*m)) h1
  rw [integral_finsetSum A hi',integral_const_mul,integral_sub' ht (integrable_const (1:ℝ)),
    integral_const,probReal_univ,one_smul,ht'] at h2
  have h3 (S : Finset ℤ) (h : S ∈ A) : errorMass (retained P μ χ) S (u S) =
      ∫ w, loss S (u S) (output χ w) ∂ensemble P μ := integral_map ha (hi S h).1
  rw [sum_congr rfl h3]
  apply h2.trans
  have hsx := small_exp (mul_nonneg h0 (tsum_nonneg hn)) hq
  calc
    _ ≤ 2*m*(2*(m * ∑' i, g i)) := mul_le_mul_of_nonneg_left
      ((sub_le_sub he (le_refl (1:ℝ))).trans hsx) (by positivity)
    _ = _ := by unfold m;ring

end Mimics.Pattern
