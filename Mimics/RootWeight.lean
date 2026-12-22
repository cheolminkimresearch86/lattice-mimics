module

public import Mimics.InwardStep

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

def weightedFn (f : ℝ → ℝ) (u : ℝ) := f u / √u

theorem weight_interval (hf : IntervalIntegrable f volume p q) (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (weightedFn f) volume p q := by
  unfold weightedFn
  simp only [div_eq_mul_inv]
  apply hf.mul_continuousOn
  exact continuous_sqrt.continuousOn.inv₀ (fun u hu => (sqrt_pos.mpr
    ((lt_min hp hq).trans_le hu.1)).ne')

theorem weight_easy (_ha : 0 ≤ A) (hf : ∀ u, |f u| ≤ A) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    |∫ t in p..q, weightedFn f t| ≤ A*|q-p| := by
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hh := one_le_sqrt.mpr ((le_min hp hq).trans ht.1.le)
  rw [Real.norm_eq_abs,weightedFn,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_self (abs_nonneg _) hh).trans (hf _)

theorem weight_residual (h : ComponentData N n K H c C b e v) (side : Bool)
    (hp : 1 ≤ p) (hq : p ≤ q) (ht : q ≤ 2*radius n K) :
    |∫ u in p..q, weightedFn (toward (radius n K) side (cells n K v)) u| ≤ 22+12*(K:ℝ) := by
  have hp0 := zero_lt_one.trans_le hp
  have hm : Measurable (toward (radius n K) side (cells n K v)) :=
    (cells_meas _ _ _).comp (tip_cont _ _).measurable
  have hi := any_interval hm (A:=3) (fun _ => h.small _) p q
  have hu : AntitoneOn (fun t : ℝ => 1/√t) (Set.Icc p q) :=
    fun i hi j _ hij => one_div_le_one_div_of_le (sqrt_pos.mpr (hp0.trans_le hi.1))
      (sqrt_le_sqrt hij)
  obtain ⟨r,hr,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hq (by positivity : 0 ≤ 1/√q) hu hi
  simp only [one_div,inv_mul_eq_div] at he
  unfold weightedFn
  rw [he,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr hp)).trans
    (toward_primitive h side ⟨hp0.le,hq.trans ht⟩ ⟨hp0.le.trans hr.1,hr.2.trans ht⟩)

theorem shift_sum (hj : 1 ≤ j) (hjD : j ≤ D) (K : ℕ) :
    ∑ i ∈ Ico j D, (Cuts.invRoot i - Cuts.invRoot (i+K)) ≤ (K:ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ i ∈ Ico j D, (Cuts.invRoot (i+K) - Cuts.invRoot (i+K+1)) =
        Cuts.invRoot (j+K)-Cuts.invRoot (D+K) := by
      have he := Finset.sum_Ico_sub (fun i => Cuts.invRoot (i+K)) hjD
      simp only [Nat.add_right_comm _ 1 K,Finset.sum_sub_distrib] at he ⊢
      linarith
    have h2 : Cuts.invRoot (j+K) ≤ 1 :=
      (Cuts.invRoot_anti (by decide : 0<1) (by omega : 1 ≤ j+K)).trans (by simp [Cuts.invRoot])
    have h3 : 0 ≤ Cuts.invRoot (D+K) := by unfold Cuts.invRoot; positivity
    simp only [Nat.cast_succ,←Nat.add_assoc,Finset.sum_sub_distrib] at h1 ih ⊢
    linarith

end Mimics.Endpoint
