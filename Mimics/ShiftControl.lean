module

public import Mimics.ShiftSlope

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {r : ℕ} {a B : ℝ}

def Ready (C : Config) :=
  ∀ (n : ℕ) (G : SchwartzMap (Coordinates n) ℂ),
    Summable (fun l : Fin n ↪ C.Label => G (fun i => (l i).1))

theorem ready_move {C : Config} (h : Ready C) (t : ℝ) : Ready (move t C) :=
  fun n G => ((Equiv.refl (Fin n)).embeddingCongr (moveLabels t C)).summable_iff.mp
    (h n (translated G (fun _ => t)))

theorem stat_move (C : Config) (F : SchwartzMap (Coordinates r) ℂ) (t u : ℝ) :
    stat F t (move u C) = stat F (t+u) C := by
  rw [stat,translate_factorial,stat]
  congr 1
  ext x
  simp [add_assoc,add_comm t u]
  rfl

theorem stat_inc {C : Config} (h : Ready C) (F : SchwartzMap (Coordinates r) ℂ) (t u v : ℝ) :
    stat (delta F u v) t C = stat F (t+u) C - stat F (t+v) C := by
  unfold stat Config.factorialSum
  rw [← (h _ (translated F (fun _ => t+u))).tsum_sub (h _ (translated F (fun _ => t+v)))]
  apply tsum_congr
  intro l
  simp [delta,add_assoc]
  rfl

theorem stat_lipschitz {C : Config} (h : Ready C) (F : SchwartzMap (Coordinates r) ℂ)
    (t : ℝ) (ht : weightSum (move t C) ≠ ∞) {u v : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ a) :
    ‖stat F (t+u) C - stat F (t+v) C‖ ≤ speed F a * |u-v| * loadAt r t C := by
  rw [← stat_inc h]
  exact (stat_abs _ _ _ ht).trans (mul_le_mul_of_nonneg_right (delta_cost F hu hv) (load_nonneg _ _ _))

theorem stat_moved_bound {C : Config} (h : Ready C) (F : SchwartzMap (Coordinates r) ℂ)
    (t : ℝ) (ht : weightSum (move t C) ≠ ∞) {u : ℝ} (hu : |u| ≤ a) :
    ‖stat F (t+u) C‖ ≤ (cost F + speed F a * a) * loadAt r t C := by
  have hh := stat_lipschitz h F t ht hu ((abs_zero.le).trans ((abs_nonneg _).trans hu))
  rw [add_zero,sub_zero] at hh
  rw [add_mul]
  refine (norm_le_insert' _ (stat F t C)).trans (add_le_add (stat_abs _ _ _ ht) ?_)
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (speed_nn _ _))
    (load_nonneg _ _ _))

end Mimics.Alignment
