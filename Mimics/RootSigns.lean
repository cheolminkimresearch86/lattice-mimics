module

public import Mimics.InnerRound
public import Mimics.ScalarSpectrum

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

theorem step_sign (m : ℕ → ℕ) (v : ℕ → ℝ) (hr : r ≤ L)
    (hs : ∀ k < L, |x-v k| < M)
    (hl : ∀ k < r, v k ≤ x) (hu : ∀ k, r ≤ k → k < L → x ≤ v k) :
    0 ≤ (-1:ℝ)^(tally m 0 L - tally m 0 r) * mask M (roots m v L) x := by
  induction L,hr using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul]
    have h (k : ℕ) (hk : k ≤ r) : 0 ≤ mask M (roots m v k) x := by
      induction k with
      | zero => simp [roots_empty,mask_nil]
      | succ k ih =>
        rw [mask_step]
        apply mul_nonneg (ih (by omega))
        apply pow_nonneg
        rcases (hl k hk).eq_or_lt with he|he
        · simp [factor,he,Cycle.angle]
        exact (angle_pos (sub_pos.mpr he) (abs_lt.mp (hs k hk)).2).le
    exact h _ le_rfl
  | succ k hk ih =>
    have hh : tally m 0 r ≤ tally m 0 k := by
      clear ih hs hu
      induction k,hk using Nat.le_induction with
      | base => exact le_rfl
      | succ l _ ih => rw [tally_end];omega
    rw [mask_step,tally_end,zero_add,show tally m 0 k+m k-tally m 0 r =
      tally m 0 k-tally m 0 r+m k by omega,pow_add,mul_mul_mul_comm,←mul_pow]
    refine mul_nonneg (ih (fun l h => hs _ (by omega)) (fun l h h' => hu l h (by omega)))
      (pow_nonneg ?_ _)
    rw [neg_one_mul,neg_nonneg]
    rcases (hu k hk (by omega)).eq_or_lt with he|he
    · simp [factor,he,Cycle.angle]
    exact (angle_neg (sub_neg.mpr he) (abs_lt.mp (hs k (by omega))).1).le

theorem even_steps (m : ℕ → ℕ) (v : ℕ → ℝ) (hr : r ≤ L)
    (hs : ∀ k < L, |x-v k| < M)
    (hl : ∀ k < r, v k ≤ x) (hu : ∀ k, r ≤ k → k < L → x ≤ v k)
    (he : (roots m v L).length%2 = 0) (hp : tally m 0 r%2 = 0) :
    0 ≤ mask M (roots m v L) x := by
  rw [root_length] at he
  have h := step_sign m v hr hs hl hu
  rwa [even_sign (by omega),one_mul] at h

theorem paired (M : ℕ) (x : ℝ) (Y : List ℝ) : 0 ≤ mask M (pairs Y) x := by
  induction Y with
  | nil => simp [pairs,mask_nil]
  | cons y l ih =>
    change 0 ≤ mask M (y::y::pairs l) x
    rw [mask_cons,mask_cons,←mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) ih

theorem move_to_period (hm : 0 < M) (hp : Function.Periodic f (M:ℝ)) (i : ℤ) :
    ∃ j : ℤ, |(j:ℝ)| ≤ M/2 ∧ f j = f i := by
  let d := round ((i:ℝ)/M)
  have hm' : 0 < (M:ℝ) := by positivity
  refine ⟨i-d*M,?_,?_⟩
  · push_cast
    rw [show (i:ℝ)-d*M = (i/M-(d:ℝ))*M by field_simp,abs_mul,abs_of_pos hm']
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round ((i:ℝ)/M)) hm'.le]
  · simpa [zsmul_eq_mul] using hp.sub_zsmul_eq (x:=(i:ℝ)) d

end Mimics.Endpoint
