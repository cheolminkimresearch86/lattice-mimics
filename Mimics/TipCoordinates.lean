module

public import Mimics.FieldComponents
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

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

def tip (R : ℝ) (side : Bool) (u : ℝ) := if side then R-u else u-R

def toward (R : ℝ) (side : Bool) (f : ℝ → ℝ) (u : ℝ) := f (tip R side u)

theorem tip_cont (R : ℝ) (side : Bool) : Continuous (tip R side) := by
  unfold tip
  cases side <;> simp <;> fun_prop

theorem tip_range (side : Bool) (h0 : 0 ≤ u) (h1 : u ≤ 2*R) : |tip R side u| ≤ R := by
  rw [abs_le]
  unfold tip
  split <;> constructor <;> linarith

theorem toward_integral (R p q : ℝ) (side : Bool) (f : ℝ → ℝ) :
    (∫ t in p..q, toward R side f t) =
      if side then ∫ y in (R-q)..(R-p), f y else ∫ y in (p-R)..(q-R), f y := by
  cases side
  · exact intervalIntegral.integral_comp_sub_right f R
  · exact intervalIntegral.integral_comp_sub_left f R

theorem toward_all (hr : 0 < R) (side : Bool) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..2*R, toward R side f t) = ∫ y, f y ∂innerVol R := by
  rw [toward_integral,innerVol,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  simp only [show R-2*R= -R by ring,sub_zero,zero_sub,show 2*R-R=R by ring,ite_self]

theorem toward_primitive (h : ComponentData N n K H c C b e v) (side : Bool)
    (hp : p ∈ Set.Icc 0 (2*radius n K)) (hq : q ∈ Set.Icc 0 (2*radius n K)) :
    |∫ u in p..q, toward (radius n K) side (cells n K v) u| ≤ 22+12*(K:ℝ) := by
  rw [toward_integral]
  split
  · exact h.primitive _ _ (tip_range true hq.1 hq.2) (tip_range true hp.1 hp.2)
  · exact h.primitive _ _ (tip_range false hp.1 hp.2) (tip_range false hq.1 hq.2)

theorem floor_other (h1 : t < D) (ht : (⌊t⌋₊:ℝ) < t) :
    ⌊(D:ℝ)-t⌋₊ = D-1-⌊t⌋₊ := by
  have h2 : ⌊t⌋₊+1 ≤ D := Nat.succ_le_of_lt (by exact_mod_cast ht.trans h1)
  have h3 := Nat.lt_floor_add_one t
  rw [Nat.floor_eq_iff (by linarith),Nat.cast_sub (by omega : ⌊t⌋₊ ≤ D-1),
    Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]
  constructor <;> linarith

theorem off_grid : ∀ᵐ t : ℝ, 0 ≤ t → (⌊t⌋₊:ℝ) < t := by
  have hu : ∀ᵐ t : ℝ, ∀ j : ℕ, t ≠ j := ae_all_iff.mpr (fun j => volume.ae_ne _)
  filter_upwards [hu] with t ht h
  exact (Nat.floor_le h).lt_of_ne (ht _).symm

theorem extend_flip (n K : ℕ) (f : ℕ → ℝ) (side : Bool) (hj : j < Cuts.len (n+K)) :
    extend n K f (Cuts.rotate (Cuts.len (n+K)) side j) =
      extend n K (Cuts.face (Cuts.len n) side f) j := by
  cases side <;> simp only [extend,Cuts.rotate,Cuts.face,Cuts.len,↓reduceIte,Bool.false_eq_true] <;>
    unfold Cuts.len at hj <;> split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem toward_cells (n K : ℕ) (side : Bool) (f : ℕ → ℝ) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 (2*radius n K) →
      toward (radius n K) side (drift n K f) t =
      stepFn (extend n K (Cuts.face (Cuts.len n) side f)) t := by
  filter_upwards [off_grid] with t h ht
  have hx := h ht.1.le
  have hy := ht.2
  rw [←length_eq] at hy
  have hj : ⌊t⌋₊ < Cuts.len (n+K) := by exact_mod_cast hx.trans hy
  rw [stepFn,←extend_flip n K f side hj,toward,drift,cells,stepFn,tip]
  cases side
  · simp [Cuts.rotate]
  · simp only [↓reduceIte,Cuts.rotate]
    rw [show radius n K-t+radius n K=(Cuts.len (n+K):ℝ)-t by rw [length_eq];ring]
    exact congrArg _ (floor_other hy hx)

end Mimics.Endpoint
