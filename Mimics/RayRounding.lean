module
public import Mimics.RayQuantiles
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1200000
variable {f : ℝ → ℝ} {R : ℝ} {u v : ℕ → ℝ}

/-- Use the eliminator directly, so that no auxiliary compiled recursion
declarations are needed in the kernel inventory. -/
def rightRoots (u : ℕ → ℝ) : ℕ → List ℝ :=
  Nat.rec (motive:=fun _ => List ℝ) [] fun k Z => Z ++ List.replicate 2 (odd u k)
def leftRoots (u : ℕ → ℝ) : ℕ → List ℝ :=
  Nat.rec (motive:=fun _ => List ℝ) [] fun k Z => List.replicate 2 (-odd u k) ++ Z

theorem right_step (u : ℕ → ℝ) (k : ℕ) : rightRoots u (k+1) =
    rightRoots u k ++ List.replicate 2 (odd u k) := rfl
theorem left_step (u : ℕ → ℝ) (k : ℕ) : leftRoots u (k+1) =
    List.replicate 2 (-odd u k) ++ leftRoots u k := rfl

theorem right_round (hu : MassScale R f u)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (hp : ∀ x > R, 0 < f x) (k : ℕ) :
    Rounded R (u (2*k)) f (rightRoots u k) := by
  induction k with
  | zero =>
    rw [mul_zero,hu.init,rightRoots]
    exact ⟨by simp,by intro f g _ _;simp [evalRoots]⟩
  | succ k ih =>
    have ha := hu.inc (show 2*k < 2*k+1 by omega)
    have hb := hu.inc (show 2*k+1 < 2*k+2 by omega)
    rw [right_step,Nat.mul_succ]
    apply join_rounded (hu.above _) (ha.trans hb).le (hi _ _) (hi _ _) ih
    apply rounded_median ha.le hb.le (hi _ _) (fun x hx => (hp _ ((hu.above _).trans_lt hx.1)).le)
      le_rfl
    · simpa using unit_mass hu hi (2*k)
    · simpa using unit_mass hu hi (2*k+1)

theorem left_round (hv : MassScale R (fun x => f (-x)) v)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (hp : ∀ x < -R, 0 < f x) (k : ℕ) :
    Rounded (-v (2*k)) (-R) f (leftRoots v k) := by
  have one (j : ℕ) : (∫ x in -v (j+1)..-v j, f x) = 1 := by
    rw [←intervalIntegral.integral_comp_neg]
    have he := hv.mass (j+1)
    rw [intervalIntegral.integral_comp_neg,Nat.cast_succ] at he
    have hh := hv.mass j
    rw [intervalIntegral.integral_comp_neg] at hh
    rw [intervalIntegral.integral_comp_neg]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hi (-v (j+1)) (-v j)) (hi (-v j) (-R))
    linarith
  induction k with
  | zero =>
    rw [mul_zero,hv.init,leftRoots]
    exact ⟨by simp,by intro f g _ _;simp [evalRoots]⟩
  | succ k ih =>
    have ha := neg_lt_neg (hv.inc (show 2*k < 2*k+1 by omega))
    have hb := neg_lt_neg (hv.inc (show 2*k+1 < 2*k+2 by omega))
    rw [left_step,Nat.mul_succ]
    apply join_rounded (hb.trans ha).le (neg_le_neg (hv.above _)) (hi _ _) (hi _ _) _ ih
    apply rounded_median hb.le ha.le (hi _ _)
      (fun x hx => (hp _ (hx.2.trans_le (neg_le_neg (hv.above _)))).le) le_rfl
    · simpa using one (2*k+1)
    · simpa using one (2*k)

variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ}

def truncation (n K : ℕ) (S : Finset ℤ) (u v : ℕ → ℝ) (k : ℕ) :=
  leftRoots v k ++ rootsInside n K S ++ rightRoots u k

theorem ray_discrepancy (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hp : ExteriorPos N n K ρ S)
    (hu : MassScale (radius n K) (sigma N n K ρ S) u)
    (hv : MassScale (radius n K) (fun x => sigma N n K ρ S (-x)) v) (k : ℕ) :
    Rounded (-v (2*k)) (u (2*k)) (sigma N n K ρ S) (truncation n K S u v k) := by
  have hi := sigma_int hm n K S
  have hl := left_round hv hi (fun x hx => sigma_pos hp (lt_abs.mpr (.inr (by linarith)))) k
  have hr := right_round hu hi (fun x hx => sigma_pos hp (lt_abs.mpr (.inl hx))) k
  have h0 := positive_radius n K
  have hh := join_rounded (neg_le_neg (hv.above (2*k))) (by linarith) (hi _ _) (hi _ _)
    hl (inner_rounded hm n K S)
  exact join_rounded (by linarith [hv.above (2*k)]) (hu.above _) (hi _ _) (hi _ _) hh hr
end Mimics.Rays
