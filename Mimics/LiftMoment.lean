module

public import Mimics.LiftLaw

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}


def moment0 (g : ℕ → ℝ) (μ : ProbabilityMeasure Path3) :=
  ∫ X, g (readPath X 0) ∂(μ : Measure Path3)

def fall2 (n : ℕ) := (n.descFactorial 2:ℝ)

theorem fall2_eq (n : ℕ) : fall2 n = (n:ℝ)*(n-1:ℝ) := by
  cases n with
  | zero => simp [fall2]
  | succ n => rw [fall2,Nat.descFactorial_succ,Nat.descFactorial_one];push_cast; simp;ring

theorem moment0_cont (g : ℕ → ℝ) : Continuous (moment0 g) := by
  have h : Continuous (fun X => g (readPath X 0)) :=
    continuous_of_discreteTopology.comp ((continuous_apply _).comp read_cont)
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,h⟩ : ContinuousMap Path3 ℝ)

theorem read_lift (h : StrongCircle M L H c w) {z : Fin L → Fin M} (hz : w z ≠ 0)
    (j : Fin M) (i : ℤ) :
    readPath (periodic3 h.grid (z,j)) i = occ z (Thin.rotation h.grid i j) := by
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h.cap z hz _))

theorem mix_moment (h : StrongCircle M L H c w) (g : ℕ → ℝ) :
    moment0 g (approx h) = (∑ z, w z * ∑ j, g (occ z j)) / M := by
  rw [moment0,mix_integral h,Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hz : w z = 0
  · simp [share,hz]
  rw [read_lift h hz,Thin.rotation,add_zero,residue_self,smul_eq_mul,share]
  ring

theorem occ_mass (z : Fin L → Fin M) : ∑ j, occ z j = L := by
  unfold occ
  rw [sum_comm]
  simp

theorem approx_mean (h : StrongCircle M L H c w) :
    moment0 Nat.cast (approx h) = (L:ℝ)/M := by
  rw [mix_moment]
  simp only [←Nat.cast_sum,occ_mass,←sum_mul,h.mass,one_mul]

theorem approx_contact (h : StrongCircle M L H c w) :
    c*((L:ℝ)/M) ≤ moment0 fall2 (approx h) := by
  rw [mix_moment,←mul_div_assoc]
  simp only [fall2_eq]
  exact div_le_div_of_nonneg_right h.gain (by positivity)

end Mimics.Quad
