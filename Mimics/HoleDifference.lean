module

public import Mimics.HoleCancel

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform

def mass (d s : ℝ) (n : ℕ) (x : ℝ) :=
  sineKernel (d*x)^2 * sineKernel (d*(x-s))^2 * strand d s 2 n x ^ 2

def drift (d s : ℝ) (n : ℕ) (x : ℝ) :=
  (π*d)^2 * x * (x-s) * mass d s n x

def flux (d s : ℝ) (n : ℕ) (x : ℝ) :=
  x * sineKernel (d*x)^2 * strand d s 1 (n+1) x ^ 2

theorem cancel_root (d x : ℝ) :
    π*d*x * sineKernel (d*x) = sin (π*(d*x)) := by
  rw [mul_assoc π d x]
  by_cases h : d*x = 0
  · simp [h]
  · rw [sineKernel_of_ne_zero h,mul_div_cancel₀ _ (mul_ne_zero pi_ne_zero h)]

theorem strand_join (d s : ℝ) (j n m : ℕ) (x : ℝ) :
    strand d s j (n+m) x = strand d s j n x * strand d s (j+n) m x := by
  simp only [strand,prod_range_add,Nat.add_assoc]

theorem strand_head (d s : ℝ) (n : ℕ) (x : ℝ) :
    strand d s 1 (n+1) x = strand d s 2 n x * root d s x := by
  rw [strand,prod_range_succ',strand]
  simp [Nat.add_comm 1, Nat.add_comm 2, Nat.add_assoc]

theorem strand_move (d s : ℝ) (n : ℕ) (x : ℝ) :
    strand d s 1 n (x-s) = strand d s 2 n x := by
  unfold strand
  apply prod_congr rfl
  intro i _
  unfold root
  push_cast
  congr 3
  ring

theorem strand_tail {d s : ℝ} {n : ℕ} (hn : d*((n:ℝ)+2)*s = 1) (x : ℝ) :
    strand d s 1 (n+1) (x-s) = strand d s 2 n x * -sin (π*(d*x)) := by
  rw [strand_move,strand_succ]
  congr 1
  unfold root
  push_cast
  rw [show π * (d * (x - (2+n)*s)) = π * (d*x) - π by
    linear_combination -π * hn,sin_sub_pi]

theorem flux_diff {d s : ℝ} {n : ℕ} (hn : d*((n:ℝ)+2)*s = 1) (x : ℝ) :
    flux d s n (x-s) - flux d s n x = s * drift d s n x := by
  rw [flux,flux,strand_tail hn,strand_head,root,← cancel_root,← cancel_root,drift,mass]
  ring


theorem strand_cont (d s : ℝ) (j n : ℕ) : Continuous (strand d s j n) := by
  unfold strand root
  fun_prop

theorem strand_bound (d s : ℝ) (j n : ℕ) (x : ℝ) : |strand d s j n x| ≤ 1 := by
  rw [strand,abs_prod]
  exact (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _)
    (fun _ _ => abs_sin_le_one _)).trans_eq (by simp)

theorem mass_cont (d s : ℝ) (n : ℕ) : Continuous (mass d s n) := by
  unfold mass
  exact ((continuous_sineKernel.comp (by fun_prop : Continuous fun x : ℝ => d*x)).pow 2 |>.mul
    ((continuous_sineKernel.comp (by fun_prop : Continuous fun x : ℝ => d*(x-s))).pow 2)).mul
    ((strand_cont _ _ _ _).pow 2)

theorem mass_nn (d s : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ mass d s n x := by unfold mass;positivity

end Mimics.Hole
