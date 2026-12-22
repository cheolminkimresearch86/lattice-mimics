module

public import Mimics.ClipRemote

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

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Mimics.Quad Mimics.Cycle

def farSide (T : ℝ) := (Set.Ioi (T/4)).indicator (fun z : ℝ => 1/z^2)

theorem far_area (hT : 0 < T) :
    Integrable (farSide T) ∧ (∫ z, farSide T z) = 4/T := by
  have he : farSide T = (Set.Ioi (T/4)).indicator (fun z : ℝ => z ^ (-(2:ℝ))) := by
    apply Set.indicator_congr
    intro z hz
    have hp : 0 < z := lt_trans (by positivity : 0 < T/4) hz
    dsimp only
    rw [Real.rpow_neg hp.le,Real.rpow_two,one_div]
  rw [he]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2:ℝ)) < -1)
    (by positivity : 0 < T/4)).integrable_indicator measurableSet_Ioi,?_⟩
  rw [integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num)
    (by positivity),show (-(2:ℝ))+1 = -1 by norm_num,Real.rpow_neg_one]
  field_simp

theorem far_bound (hT : 0 < T)
    (hz : z ∉ Set.Ioc (-(T/2)) (T/2)) :
    T/2 ≤ |z| ∧ 1/|z|^2 ≤ farSide T z + farSide T (-z) := by
  have h : T/2 ≤ |z| := le_of_not_gt fun hh => hz (Set.Ioo_subset_Ioc_self (abs_lt.mp hh))
  refine ⟨h,?_⟩
  rcases le_total 0 z with he|he
  · rw [abs_of_nonneg he] at h
    simp [farSide,Set.indicator,show T/4 < z by linarith,show ¬T/4 < -z by linarith]
  rw [abs_of_nonpos he] at h
  simp [farSide,Set.indicator,show T/4 < -z by linarith,show ¬T/4 < z by linarith]

theorem period_mass (hT : 0 < T) (hu : 6*(N:ℝ) ≤ T/2) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (S : Finset ℤ) :
    |(∫ z in -(T/2)..(T/2), adjustment N n K ρ S z)| ≤ 1152*(N:ℝ)^2/T := by
  let J := Set.Ioc (-(T/2)) (T/2)
  let Z := adjustment N n K ρ S
  obtain ⟨hi,he,_,hb,_⟩ := field_bounds hn hk hm S
  change Integrable Z at hi
  have h0 : (∫ z, Z z) = 0 := he
  have h1 := integral_add_compl (f:=Z) (s:=J) measurableSet_Ioc hi
  rw [h0] at h1
  rw [intervalIntegral.integral_of_le (by linarith),eq_neg_of_add_eq_zero_left h1,abs_neg,
    ←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  obtain ⟨hf,hf'⟩ := far_area hT
  let G := fun z => 144*(N:ℝ)^2 * (farSide T z + farSide T (-z))
  have hg : Integrable G := (hf.add hf.comp_neg).const_mul _
  calc
    _ ≤ ∫ z in Jᶜ, G z := by
      apply setIntegral_mono_on hi.norm.integrableOn hg.integrableOn measurableSet_Ioc.compl
      intro z hz
      obtain ⟨h2,h3⟩ := far_bound hT hz
      have hr := radius_le hn hk
      have ht := positive_radius n K
      rw [Real.norm_eq_abs]
      apply ((hb z (by linarith)).2 (by linarith)).trans
      unfold G
      convert mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 144*(N:ℝ)^2) using 1
      ring
    _ ≤ ∫ z, G z := setIntegral_le_integral hg (ae_of_all _ (fun z => by
      unfold G farSide
      apply mul_nonneg (by positivity)
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)))
    _ = _ := by
      unfold G
      rw [integral_const_mul,integral_add hf hf.comp_neg,integral_neg_eq_self,hf']
      ring

end Mimics.Endpoint
