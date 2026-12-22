module

public import Mimics.TipCoordinates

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

def inward (n K : ℕ) (side : Bool) (w : ℕ → ℝ) :=
  toward (radius n K) side (drift n K w)
def gridline (K j : ℕ) : ℝ := (K:ℝ)+j

theorem grid_next (K j : ℕ) : gridline K (j+1) = gridline K j + 1 := by
  simp [gridline,add_assoc]
theorem grid_le {i : ℕ} (h : i ≤ j) (K : ℕ) : gridline K i ≤ gridline K j :=
  add_le_add_right (by exact_mod_cast h) _
theorem grid_end (n K : ℕ) : gridline K (Cuts.len n) + K = 2*radius n K := by
  unfold gridline radius Cuts.len;push_cast;ring

theorem inward_meas (n K : ℕ) (side : Bool) (w : ℕ → ℝ) :
    Measurable (inward n K side w) :=
  (cells_meas _ _ _).comp (tip_cont _ _).measurable

theorem inward_bound (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (K : ℕ) (side : Bool) (u : ℝ) : |inward n K side w u| ≤ A := by
  unfold inward toward drift cells stepFn extend
  split
  · exact hw _ (by omega)
  · simpa

theorem any_interval (hm : Measurable f) (hf : ∀ t, |f t| ≤ A) (p q : ℝ) :
    IntervalIntegrable f volume p q := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C:=A) measure_Ioc_lt_top.ne).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hf _)

theorem interval_inward (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (K : ℕ) (side : Bool) (p q : ℝ) :
    IntervalIntegrable (inward n K side w) volume p q :=
  any_interval (inward_meas _ _ _ _) (inward_bound ha hw K side) p q

theorem single_inward (hj : j < Cuts.len n) (K : ℕ) (side : Bool) (w : ℕ → ℝ) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioc (gridline K j) (gridline K (j+1)) →
      inward n K side w t = Cuts.face (Cuts.len n) side w j := by
  filter_upwards [toward_cells n K side w,volume.ae_ne (gridline K (j+1))] with t ht hne hu
  have h1 := hu.1
  have h2 := hu.2.lt_of_ne hne
  have hp : 0 < t := (show 0 ≤ gridline K j by unfold gridline; positivity).trans_lt h1
  have hq := h2.trans_le (grid_le hj K)
  have hc := ht ⟨hp,by rw [←grid_end];exact hq.trans_le (le_add_of_nonneg_right (by positivity))⟩
  have hf : ⌊t⌋₊ = K+j := by
    rw [Nat.floor_eq_iff hp.le,Nat.cast_add]
    rw [grid_next] at h2
    exact ⟨h1.le,h2⟩
  rw [inward,hc,stepFn,hf,extend,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem guard_zero (n K : ℕ) (side : Bool) (w : ℕ → ℝ) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 (2*radius n K) →
      t < (K:ℝ) ∨ gridline K (Cuts.len n) ≤ t → inward n K side w t = 0 := by
  filter_upwards [toward_cells n K side w] with t ht h hin
  rw [inward,ht h,stepFn,extend,ite_eq_right]
  rcases hin with hl|hr
  · have : ⌊t⌋₊ < K := by exact_mod_cast (Nat.floor_le h.1.le).trans_lt hl
    omega
  · have : K+Cuts.len n ≤ ⌊t⌋₊ := Nat.le_floor (by rw [Nat.cast_add];exact hr)
    omega

theorem inward_mass (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (hjl : j+l ≤ Cuts.len n) (K : ℕ) (side : Bool) :
    (∫ t in gridline K j..gridline K (j+l), inward n K side w t) =
      Cuts.mass (Cuts.face (Cuts.len n) side w) j l := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_add_right j l)
    (a:=gridline K) (fun _ _ => interval_inward ha hw K side _ _),Cuts.mass]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := (Finset.mem_Ico.mp hi).2.trans_le hjl
  rw [intervalIntegral.integral_congr_ae (g:=fun _ => Cuts.face (Cuts.len n) side w i)
    (by rw [Set.uIoc_of_le (grid_le (Nat.le_succ i) K)];exact single_inward hh K side w),
    intervalIntegral.integral_const,grid_next,add_sub_cancel_left,one_smul]

end Mimics.Endpoint
