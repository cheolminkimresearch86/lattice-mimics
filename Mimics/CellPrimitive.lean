module

public import Mimics.InnerCells

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {N n m D K j l k : ℕ} {S : Finset ℤ} {H ρ c C : ℝ}

open Scalar
variable {L i r : ℕ} {U : Finset (Fin (L+1))}

variable {f : ℕ → ℝ} {x y R : ℝ}

def stepFn (f : ℕ → ℝ) (t : ℝ) := f ⌊t⌋₊

theorem step_meas (f : ℕ → ℝ) : Measurable (stepFn f) :=
  (measurable_of_countable f).comp measurable_id.nat_floor

theorem step_integrable (hb : ∀ j, |f j| ≤ 3) (x y : ℝ) :
    IntervalIntegrable (stepFn f) volume x y := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C:=(3:ℝ)) (measure_Ioc_lt_top.ne)).mono'
    (step_meas f).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs];exact hb _)

theorem step_one (f : ℕ → ℝ) (hx : (j:ℝ) ≤ x) (hy : x ≤ (j:ℝ)+1) :
    (∫ t in (j:ℝ)..x, stepFn f t) = (x-j)*f j := by
  have hc : Set.EqOn (stepFn f) (fun _ => f j) (Set.Ico (j:ℝ) x) := by
    intro t ht
    rw [stepFn,(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans ht.1)).mpr
      ⟨ht.1,ht.2.trans_le hy⟩]
  rw [intervalIntegral.integral_of_le hx,←integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico hc,integral_Ico_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hx,intervalIntegral.integral_const,smul_eq_mul]

theorem step_full (hb : ∀ j, |f j| ≤ 3) (m : ℕ) :
    (∫ t in (0:ℝ)..(m:ℝ), stepFn f t) = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,←intervalIntegral.integral_add_adjacent_intervals
      (step_integrable hb 0 (m:ℝ)) (step_integrable hb _ _),ih,
      step_one f (le_add_of_nonneg_right zero_le_one) le_rfl,add_sub_cancel_left,
      one_mul,sum_range_succ]

theorem step_bound (hb : ∀ j, |f j| ≤ 3) (hp : ∀ m ≤ L, |∑ i ∈ range m, f i| ≤ C)
    (hx : 0 ≤ x) (hy : x ≤ L) :
    |∫ t in (0:ℝ)..x, stepFn f t| ≤ C+3 := by
  have ht := Nat.floor_le hx
  have h1 := Nat.lt_floor_add_one x
  have hm : ⌊x⌋₊ ≤ L := by exact_mod_cast ht.trans hy
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (step_integrable hb 0 (⌊x⌋₊:ℝ)) (step_integrable hb _ _),step_full hb,
    step_one f ht h1.le]
  apply (abs_add_le _ _).trans
  apply add_le_add (hp _ hm)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hb _)

def radius (n K : ℕ) : ℝ := n + (K:ℝ) + 1/2

def cells (n K : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  stepFn f (x+radius n K)

theorem length_eq (n K : ℕ) : (Cuts.len (n+K):ℝ) = 2 * radius n K := by
  unfold Cuts.len radius
  push_cast;ring

theorem cell_value (f : ℕ → ℝ) (n K j : ℕ)
    (hx : x ∈ Set.Ico ((j:ℝ)-n-K-1/2) ((j:ℝ)-n-K+1/2)) :
    cells n K f x = f j := by
  have h : x+radius n K ∈ Set.Ico (j:ℝ) ((j:ℝ)+1) := by
    unfold radius;constructor <;> linarith [hx.1,hx.2]
  rw [cells,stepFn,(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).mpr h]

theorem cell_bound (hb : ∀ j, |f j| ≤ 3)
    (hp : ∀ m ≤ Cuts.len (n+K), |∑ i ∈ range m, f i| ≤ C)
    (hx : |x| ≤ radius n K) (hy : |y| ≤ radius n K) :
    |∫ t in x..y, cells n K f t| ≤ 2*(C+3) := by
  rw [abs_le] at hx hy
  rw [show cells n K f = (fun t => stepFn f (t+radius n K)) from rfl,
    intervalIntegral.integral_comp_add_right,
    ←sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (step_integrable hb 0 (x+radius n K)) (step_integrable hb _ (y+radius n K))).symm]
  apply (abs_sub _ _).trans
  rw [two_mul]
  exact add_le_add (step_bound hb hp (by linarith) (by rw [length_eq];linarith))
    (step_bound hb hp (by linarith) (by rw [length_eq];linarith))

end Mimics.Endpoint
