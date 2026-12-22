module

public import Mimics.LogVariation
public import Mimics.StrictFrequency

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}
open Real Mimics.Cycle
open Quad (block block_turn block_add forward sn)
variable {E : ℝ} {T : Finset (Fin M)} {z : ℕ → ℕ}

theorem cyclic_prefix (hh : Regular M z b E) (hz : ∀ k, z (k+M) = z k)
    (j : Fin M) (k : ℕ) (hk : k ≤ M) :
    |block (forward j.val (Quad.centered z b)) 0 k| ≤ 3*E := by
  let g := Quad.centered z b
  have hp (n) (hn : n ≤ M) : |block g 0 n| ≤ E := by simpa [block,g,Quad.centered] using hh n hn
  have hE : 0 ≤ E := (abs_nonneg _).trans (hp 0 (Nat.zero_le _))
  have he : block (forward j.val g) 0 k = block g j.val k := by simp [block,forward]
  rw [he]
  have ha := block_add g 0 j.val k
  rw [zero_add] at ha
  have hm (r : ℕ) : block g M r = block g 0 r := by
    simp only [block,g,Quad.centered,zero_add,add_comm M,hz]
  have hl := abs_le.mp (hp j.val j.isLt.le)
  rw [abs_le]
  by_cases hu : j.val+k ≤ M
  · constructor <;> linarith [abs_le.mp (hp _ hu)]
  · have hx := block_add g 0 M (j.val+k-M)
    rw [Nat.add_sub_of_le (by omega : M ≤ j.val+k),zero_add,hm] at hx
    constructor <;> linarith [abs_le.mp (hp M le_rfl),abs_le.mp (hp (j.val+k-M) (by omega))]

def energy (z : ℕ → ℕ) (j : Fin M) :=
  ∑ k ∈ range M, (z k:ℝ) * clipped M ((k:ℝ)-j.val)

def flat (M : ℕ) (b : ℝ) := ∑ k ∈ range M, b * clipped M k

theorem energy_gap (hh : Regular M z b E) (hz : ∀ k, z (k+M) = z k)
    (j : Fin M) : |energy z j - flat M b| ≤ 81*E*log M := by
  have hm : 0 < M := by have := j.isLt;omega
  have hE : 0 ≤ E := (abs_nonneg _).trans (hh 0 (by omega))
  let f (k : ℕ) := (z k:ℝ) * clipped M ((k:ℝ)-j.val)
  have hper (k : ℕ) : f (k+M) = f k := by
    unfold f
    rw [hz,Nat.cast_add,show (k:ℝ)+M-j.val=(k-j.val)+M by ring,clipped,Quad.sn_period hm]
    rfl
  have he : energy z j = block f j.val M := by
    rw [block_turn f hper];simp [block,energy,f]
  have hx := clipped_step hm (by linarith : 0 ≤ 3*E) (cyclic_prefix hh hz j)
  rw [he,block,flat,←sum_sub_distrib]
  simp only [block,zero_add,Pi.mul_apply,Quad.centered,forward,sub_mul] at hx
  simp only [f,Nat.cast_add,add_sub_cancel_left]
  linarith

theorem clip_exact (j : Fin M) (hk : k < M) (hne : k ≠ j.val) :
    clipped M ((k:ℝ)-j.val) = log |factor M k j.val| := by
  have hm := j.isLt
  have h1 : 1 ≤ |(k:ℝ)-j.val| := by
    exact_mod_cast (show (1:ℤ) ≤ |(k:ℤ)-j.val| by rw [le_abs];omega)
  have h2 : |(k:ℝ)-j.val| + 1 ≤ M := by
    exact_mod_cast (show |(k:ℤ)-j.val| + 1 ≤ M by rw [←le_sub_iff_add_le,abs_le];omega)
  rw [clipped,max_eq_right (Quad.sn_unit (by omega) (by linarith) (by linarith)),
    ←Quad.sn_neg,neg_sub]
  rfl

theorem mask_log (j : Fin M) (hz : z j.val = 0) (n : ℕ) (hn : n ≤ M) :
    log |mask M (roots z Nat.cast n) j.val| =
      (∑ k ∈ range n, (z k:ℝ) * clipped M ((k:ℝ)-j.val)) ∧
    mask M (roots z Nat.cast n) j.val ≠ 0 := by
  induction n with
  | zero => simp [roots_empty,mask_nil]
  | succ n ih =>
    obtain ⟨he,hp⟩ := ih (by omega)
    rw [mask_step,sum_range_succ]
    by_cases hx : n = j.val
    · subst n;simp [hz,hp,he]
    have hh : factor M n j.val ≠ 0 := by
      rcases lt_or_gt_of_ne hx with h|h
      · exact (angle_pos (by exact sub_pos.mpr (by exact_mod_cast h))
          (by have := j.isLt;exact_mod_cast (show (j.val:ℤ)-n < M by omega))).ne'
      · exact (angle_neg (sub_neg.mpr (by exact_mod_cast h))
          (by have := j.isLt;exact_mod_cast (show -(M:ℤ) < (j.val:ℤ)-n by omega))).ne
    rw [abs_mul,abs_pow,log_mul (abs_ne_zero.mpr hp) (pow_ne_zero _ (abs_ne_zero.mpr hh)),
      he,log_pow,clip_exact j (by omega) hx]
    exact ⟨rfl,mul_ne_zero hp (pow_ne_zero _ hh)⟩

end Mimics.Pattern
