module

public import Mimics.CriticalDecay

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

open Work2 Work2.Cutoffs Work2.Model
variable {B : ℝ} {o : ℤ}

theorem local_combine {v' w' : ℝ} (hN : (1024:ℝ) ≤ N) (he : M=N^7)
    (hv : 0 ≤ v')
    (ha : u ≤ exp (24*N) * v')
    (hb : |(o:ℝ)| ≤ M/2 → u ≤ exp (-232*log N) * v')
    (hc : 1/4 ≤ w') :
    u * localWindow N ((o:ℝ)/M) ≤ Pattern.envelope N o * (v' * w') := by
  have hp : (16:ℝ) ≤ N := by linarith
  have hn : 16 ≤ N := by exact_mod_cast hp
  have hM : (0:ℝ) < M := by rw [he,Nat.cast_pow];positivity
  let t := (o:ℝ)/M
  have he' : |t| = |(o:ℝ)| / (N:ℝ)^7 := by
    rw [show t=(o:ℝ)/M from rfl,abs_div,abs_of_pos hM,he,Nat.cast_pow]
  rw [Pattern.envelope,←he',div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  calc
    u * (localWindow N t * (1+|t|)^6) ≤ 64 * exp (-232*log N) * v' := by
      rcases le_total |(o:ℝ)| (M/2) with hl|hl
      · exact (mul_le_mul (hb hl) (local_high hn t)
          (mul_nonneg (local_nn _ _) (by positivity)) (by positivity)).trans_eq (by ring)
      have ht : 1/2 ≤ |t| := by
        unfold t;rw [abs_div,abs_of_pos hM,le_div_iff₀ hM];linarith
      apply (mul_le_mul ha (local_far hn ht) (mul_nonneg (local_nn _ _) (by positivity))
        (by positivity)).trans
      convert mul_le_mul_of_nonneg_right (exponent_far hN)
        (by positivity : 0 ≤ 64*v') using 1 <;> ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (absorb_fixed hp) hv).trans
      rw [mul_assoc,mul_comm (1/4:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hv) (by positivity)

end Mimics.Endpoint
