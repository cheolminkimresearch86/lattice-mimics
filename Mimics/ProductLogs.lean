module

public import Mimics.ClipCost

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

def clearRoots (M : ℕ) (Z : List ℝ) (x : ℝ) :=
  ∀ z ∈ Z, 1 ≤ |x-z| ∧ |x-z| ≤ M-1

theorem log_mask (hm : 0 < M) (h : mask M Z x ≠ 0) :
    log |mask M Z x| + Z.length * log (M/π) =
      evalRoots Z (fun z => log (chord M (x-z))) := by
  induction Z with
  | nil => simp [mask_nil,evalRoots]
  | cons y Y ih =>
    rw [mask_cons] at h ⊢
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    rw [List.length_cons,Nat.cast_succ,abs_mul,log_mul (abs_ne_zero.mpr ha) (abs_ne_zero.mpr hb),
      show evalRoots (y::Y) _ = log (chord M (x-y)) +
        evalRoots Y (fun z => log (chord M (x-z))) from rfl,←ih hb]
    rw [show chord M (x-y) = M/π * |Scalar.factor M y x| from rfl,
      log_mul (by positivity) (abs_ne_zero.mpr ha)]
    ring

theorem upper_mask (hm : 0 < M) (h : mask M Z x ≠ 0) (N : ℕ) :
    log |mask M Z x| + Z.length * log (M/π) ≤
      evalRoots Z (fun z => clipLog N M (x-z)) := by
  rw [log_mask hm h]
  induction Z with
  | nil => exact le_rfl
  | cons y Y ih =>
    rw [mask_cons] at h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    change log (chord M (x-y)) + evalRoots Y _ ≤ clipLog N M (x-y) + evalRoots Y _
    apply add_le_add _ (ih hb)
    have hp : 0 < chord M (x-y) := mul_pos (by positivity : 0 < M/π) (abs_pos.mpr ha)
    exact log_le_log hp (le_max_right _ _)

theorem clear_bound (hN : (16:ℝ) ≤ N) (hm : 0 < M)
    (hd : 1 ≤ |x-z| ∧ |x-z| ≤ M-1) :
    Scalar.factor M z x ≠ 0 ∧ clipLog N M (x-z) = log (chord M (x-z)) := by
  have hp : (0:ℝ) < N := by linarith
  have hs := sn_unit hm (by linarith [hd.1] : 1/2 ≤ |x-z|) (by linarith [hd.2])
  have h1 : 1/(8*(N:ℝ)) ≤ chord M (x-z) := by
    calc
      _ ≤ 1/π := by gcongr;linarith [pi_lt_four]
      _ = M/π*(1/(M:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  exact ⟨abs_pos.mp (lt_of_lt_of_le (by positivity : (0:ℝ)<1/M) hs),
    by rw [clipLog,max_eq_right h1]⟩

theorem exact_mask (hN : (16:ℝ) ≤ N) (hm : 0 < M) (hd : clearRoots M Z x) :
    mask M Z x ≠ 0 ∧ log |mask M Z x| + Z.length * log (M/π) =
      evalRoots Z (fun z => clipLog N M (x-z)) := by
  have h0 : mask M Z x ≠ 0 := by
    induction Z with
    | nil => simp [mask_nil]
    | cons y Y ih =>
      rw [mask_cons]
      exact mul_ne_zero (clear_bound hN hm (hd _ (by simp))).1
        (ih (fun _ h => hd _ (List.mem_cons_of_mem _ h)))
  refine ⟨h0,?_⟩
  rw [log_mask hm h0,evalRoots,evalRoots]
  exact congrArg List.sum (List.map_congr_left fun _ h => (clear_bound hN hm (hd _ h)).2.symm)

end Mimics.Endpoint
