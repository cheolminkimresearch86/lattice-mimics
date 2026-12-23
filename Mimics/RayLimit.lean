module
public import Mimics.RayBalance
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

theorem ends (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1)
    (hu : MassScale (radius n K) (sigma N n K ρ S) u)
    (hv : MassScale (radius n K) (fun x => sigma N n K ρ S (-x)) v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      |u (2*k)-v (2*k)| ≤ B ∧
      2*(k:ℝ)-B ≤ u (2*k) ∧ 2*(k:ℝ)-B ≤ v (2*k) := by
  let g := adjustment N n K ρ S
  let R := radius n K
  let m := density N ρ
  have h0 : 0 < m := hm.1
  have h1 : m ≤ 1 := hm.2
  have hi : Integrable g := (zeta_mass (field_bdd ⟨hm.1.le,hm.2⟩ n K S)).1
  let D := budget g + budget (fun x => g (-x))
  have hg : 0 ≤ budget g := integral_nonneg fun _ => norm_nonneg _
  have hf : 0 ≤ budget (fun x => g (-x)) := integral_nonneg fun _ => norm_nonneg _
  have hd : 0 ≤ D := add_nonneg hg hf
  have hb := div_nonneg hd h0.le
  refine ⟨D/m,hb,?_⟩
  intro k
  have h2 := mass_error hi (hu.above (2*k)) m
  have h3 := mass_error hi.comp_neg (hv.above (2*k)) m
  change |(∫ x in R..u (2*k), sigma N n K ρ S x) - _| ≤ _ at h2
  change |(∫ x in R..v (2*k), sigma N n K ρ S (-x)) - _| ≤ _ at h3
  rw [hu.mass,abs_le] at h2
  rw [hv.mass,abs_le] at h3
  push_cast at h2 h3
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ h0,←abs_of_pos h0,←abs_mul,abs_le]
    unfold D
    constructor <;> linarith
  · have ha := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hu.above (2*k)))
    have hh : D ≤ D/m := (le_div_iff₀ h0).mpr (mul_le_of_le_one_right hd h1)
    unfold D at *
    linarith [positive_radius n K]
  · have ha := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hv.above (2*k)))
    have hh : D ≤ D/m := (le_div_iff₀ h0).mpr (mul_le_of_le_one_right hd h1)
    unfold D at *
    linarith [positive_radius n K]

theorem background (hd : 0 < d) (x y : ℝ) (hb : 0 ≤ A)
    (he : ∀ k : ℕ, |u (2*k)-v (2*k)| ≤ A ∧
      2*(k:ℝ)-A ≤ u (2*k) ∧ 2*(k:ℝ)-A ≤ v (2*k)) :
    Tendsto (fun k => ∫ z in -v (2*k)..u (2*k), test d x y z) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop |x-y|
  have hl := ht.mul_const (A+|x+y|)
  rw [zero_mul] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (A+|x|+|y|+1))] with k hk
  have h0 : 0 < (k:ℝ) := by linarith [abs_nonneg x,abs_nonneg y]
  obtain ⟨hu,h1,h2⟩ := he k
  have hc := test_cont hd x y
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ (x+y+v (2*k))) (hc.intervalIntegrable _ _),mirror,zero_add]
  have hx := abs_le.mp (le_refl |x|)
  have hy := abs_le.mp (le_refl |y|)
  apply (far_strip hd h0 (by linarith) (by linarith) (by linarith) (by linarith)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show u (2*k)-(x+y+v (2*k)) = u (2*k)-v (2*k)-(x+y) by ring]
  exact (abs_sub _ _).trans (add_le_add hu le_rfl)

theorem sigma_limit (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1)
    (hu : MassScale (radius n K) (sigma N n K ρ S) u)
    (hv : MassScale (radius n K) (fun x => sigma N n K ρ S (-x)) v) (j i : ℤ) :
    ∃ D : ℝ, D ≤ potential (radius n K) (field N n K ρ S) j -
        potential (radius n K) (field N n K ρ S) i + 32 ∧
      Tendsto (fun k => ∫ z in -v (2*k)..u (2*k), sigma N n K ρ S z * test (width N) j i z)
        atTop (𝓝 D) := by
  have hd : 0 < width N := by
    have : (0:ℝ)<N := by linarith
    unfold width;positivity
  obtain ⟨B,hb,he⟩ := ends hm hu hv
  have ht : Tendsto (fun k : ℕ => 2*(k:ℝ)-B) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)]
      with k hk
    linarith
  have h1 := tendsto_atTop_mono' _ (Eventually.of_forall fun k => (he k).2.1) ht
  have h2 := tendsto_atTop_mono' _ (Eventually.of_forall fun k => (he k).2.2) ht
  obtain ⟨hi,hv'⟩ := pair_integral hN hn hk ⟨hm.1.le,hm.2⟩ S j i
  refine ⟨_,hv',?_⟩
  have hf := intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp h2) h1
  have hg := (background hd j i hb he).const_mul (density N ρ)
  have hh := hg.add hf
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards with k
  simp only [Function.comp_def,sigma,add_mul]
  rw [intervalIntegral.integral_add (((test_cont hd j i).intervalIntegrable _ _).const_mul _)
    hi.intervalIntegrable,intervalIntegral.integral_const_mul]
end Mimics.Rays
