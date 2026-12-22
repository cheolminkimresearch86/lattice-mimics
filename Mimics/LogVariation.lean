module

public import Mimics.StrictScale
public import Mimics.RaySum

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

def clipped (M : ℕ) (x : ℝ) := log (max (1/(M:ℝ)) (sn M x))
def orient (M : ℕ) (k : ℕ) :=
  if 2*k ≤ M then clipped M k else -clipped M k

theorem clip_size (hm : 0 < M) (x : ℝ) :
    -log M ≤ clipped M x ∧ clipped M x ≤ 0 := by
  have h1 : (1:ℝ) / M ≤ 1 :=
    div_le_self zero_le_one (by exact_mod_cast hm)
  have h2 : 0 < (1:ℝ) / M := by positivity
  have h3 : 0 < max (1/(M:ℝ)) (sn M x) := lt_max_of_lt_left h2
  unfold clipped
  refine ⟨?_,Real.log_nonpos h3.le (max_le h1 (abs_sin_le_one _))⟩
  rw [←log_inv,←one_div]
  exact log_le_log h2 (le_max_left ..)

theorem clip_inc (hm : 0 < M) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ M/2) :
    clipped M x ≤ clipped M y := by
  apply Real.log_le_log (lt_max_of_lt_left (by positivity))
  apply max_le_max le_rfl
  have hp : 0 ≤ angle M x := by unfold angle; positivity
  have hu : angle M y ≤ π/2 := by
    rw [angle,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hy pi_pos.le]
  have he : angle M x ≤ angle M y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h pi_pos.le) (by positivity)
  rw [Quad.sn,Quad.sn,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp (by linarith [pi_pos]))]
  exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu he).trans (le_abs_self _)

theorem clip_move (hm : 0 < M) {i j : ℕ} (h : i ≤ j) (hj : j ≤ M) :
    |clipped M i - clipped M j| ≤ orient M j - orient M i := by
  have hi' : (i:ℝ) ≤ j := by exact_mod_cast h
  have hj' : (j:ℝ) ≤ M := by exact_mod_cast hj
  unfold orient
  by_cases h1 : 2*i ≤ M
  · rw [ite_eq_left h1]
    by_cases h2 : 2*j ≤ M
    · have hh : (j:ℝ) ≤ M/2 := by
        have hu : (2:ℝ)*j ≤ M := by exact_mod_cast h2
        linarith
      rw [ite_eq_left h2,abs_of_nonpos (sub_nonpos.mpr (clip_inc hm (by positivity) hi' hh))]
      linarith
    · rw [ite_eq_right h2,abs_le]
      constructor <;> linarith [(clip_size hm i).2,(clip_size hm j).2]
  · rw [ite_eq_right h1,ite_eq_right (show ¬2*j ≤ M by omega)]
    have h2 : (M:ℝ) ≤ 2*i := by exact_mod_cast (by omega : M ≤ 2*i)
    have he := clip_inc hm (sub_nonneg.mpr hj') (sub_le_sub_left hi' (M:ℝ))
      (by linarith)
    simp only [clipped,Quad.sn_sub hm] at he
    rw [abs_of_nonneg (sub_nonneg.mpr (show clipped M j ≤ clipped M i from he))]
    linarith

theorem clipped_step (hm : 0 < M) {g : ℕ → ℝ} (hE : 0 ≤ E)
    (hb : ∀ k ≤ M, |block g 0 k| ≤ E) :
    |block (g * (fun k : ℕ => clipped M k)) 0 M| ≤ 27*E*log M := by
  have h : 0 ≤ log M := Real.log_nonneg (by exact_mod_cast hm)
  refine Quad.abel_bound (F:=orient M) hE h hb (fun k _ => ?_) (fun k _ => ?_)
    (fun k hk => ?_)
  · rw [abs_le];exact ⟨(clip_size hm _).1,(clip_size hm _).2.trans h⟩
  · unfold orient;split <;> rw [abs_le] <;>
      constructor <;> linarith [(clip_size hm ((0+k:ℕ):ℝ)).1,(clip_size hm ((0+k:ℕ):ℝ)).2]
  · exact clip_move hm (by omega) (by omega)

end Mimics.Pattern
