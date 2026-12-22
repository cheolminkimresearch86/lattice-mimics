module

public import Mimics.GoodWindow

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


open MeasureTheory
def avg (M L t : ℕ) (f : Finset (Fin M) → ℝ) := ∑ T, Thin.dist M L t T * f T

theorem slab_mass (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) (a : ℕ)
    (U : Finset (Fin n)) :
    (∑ T with slab hm a n T = U, Thin.dist M L t T) =
    (law hm L t).real (cylinder (Gaps.sites n) U) := by
  classical
  have he (T : Finset (Fin M)) :
      Binary.lift hm T ∈ Binary.move a ⁻¹' (cylinder (Gaps.sites n) U) ↔ slab hm a n T = U := by
    change readBits _ (Binary.move a (Binary.lift hm T)) = U ↔ _
    have hx : readBits (Gaps.sites n) (Binary.move a (Binary.lift hm T)) = slab hm a n T := by
      ext i
      unfold slab restrictBits readBits
      rw [mem_filter,mem_filter]
      simp [Binary.move,Binary.lift,Gaps.sites,seg]
      exact decide_eq_true_iff
    rw [hx]
  have h := law_event hm hl ht (Binary.move a ⁻¹' (cylinder (Gaps.sites n) U))
  simp_rw [he] at h
  rw [← h, Measure.real, ← Measure.map_apply (Binary.move_meas _)
    (read_clopen (Gaps.sites n) U).1.measurableSet, law_stationary hm hl ht]
  rfl

theorem avg_slab (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) (a : ℕ)
    (f : Finset (Fin n) → ℝ) :
    avg M L t (fun T => f (slab hm a n T)) =
    ∑ U, (law hm L t).real (cylinder (Gaps.sites n) U) * f U := by
  classical
  simp_rw [← slab_mass hm hl ht a,sum_mul,sum_filter]
  rw [sum_comm]
  simp [avg]

theorem avg_line (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) (a n : ℕ) :
    avg M L t (fun T => (line (arc T a n) : ℝ)) =
    avg M L t (fun T => (line (arc T 0 n) : ℝ)) := by
  simp_rw [arc_line hm]
  exact (avg_slab hm hl ht a (fun U => (line (Parity.read n U):ℝ))).trans
    (avg_slab hm hl ht 0 _).symm

theorem avg_bit (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) (a : ℕ) :
    avg M L t (fun T => (bit T a:ℝ)) = avg M L t (fun T => (bit T 0:ℝ)) := by
  have h (T : Finset (Fin M)) (a : ℕ) : bit T a = (slab hm a 1 T).card := by
    rw [← bit_count hm];simp [tally]
  simp_rw [h]
  exact (avg_slab hm hl ht a (fun U : Finset (Fin 1) => (U.card:ℝ))).trans
    (avg_slab hm hl ht 0 _).symm

theorem append_line (a b : Bool) (l : List Bool) (hl : l ≠ []) :
    line (l ++ [b]) = line l + edge (some (last a l)) (some b) := by
  have hh (x : Bool) (u : List Bool) :
      steps (some x) none (u ++ [b]) = steps (some x) none u +
        edge (some (last x u)) (some b) := by
    induction u generalizing x with
    | nil => cases x <;> cases b <;> rfl
    | cons y u ih => rw [List.cons_append,steps_cons,steps_cons,last_cons,ih,add_assoc]
  cases l with
  | nil => contradiction
  | cons x u => simp only [line,List.cons_append,steps_cons,last_cons,hh,add_assoc]

theorem turn_increment (hm : 0 < M) (he : M%2=0) (T : Finset (Fin M)) (a : ℕ) :
    line (arc T a (M+1)) = line (arc T a M) + mark T a := by
  have ha : arc T a (M+1) =
      arc T a M ++ (if hit T a then [color a] else []) := by
    simp only [arc,List.range_succ,List.map_append,List.map_singleton,List.filter_append,
      List.filter_cons,List.filter_nil,hit_period]
    split <;> simp [color_period he]
  rw [ha,mark]
  split
  next h =>
    have hh : arc T a M ≠ [] := by
      obtain ⟨m,hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have ee := arc_cons T a m
      change M = m+1 at hm'
      rw [← hm',ite_eq_left h] at ee
      rw [ee]; simp
    rw [append_line (prev T a) _ _ hh,← prev_walk,prev_period T he]
  next => simp

theorem avg_mark (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L) (a : ℕ) :
    avg M L t (fun T => (mark T a:ℝ)) = avg M L t (fun T => (mark T 0:ℝ)) := by
  have h := avg_line hm hl ht a (M+1)
  have h' := avg_line hm hl ht a M
  simp only [avg,turn_increment hm he,Nat.cast_add,mul_add,sum_add_distrib] at *
  linarith

end Mimics.Quad
