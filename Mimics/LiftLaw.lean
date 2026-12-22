module

public import Mimics.Hits

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}


abbrev Path3 := ℤ → Fin 3
abbrev Marked (M L : ℕ) := (Fin L → Fin M) × Fin M

def readPath (X : Path3) : Counts := fun i => (X i).val
def roll (k : ℤ) (X : Path3) : Path3 := fun i => X (i+k)

theorem read_cont : Continuous readPath :=
  continuous_pi fun i => (continuous_of_discreteTopology (f:=Fin.val)).comp (continuous_apply i)

theorem roll_cont (k : ℤ) : Continuous (roll k) := continuous_pi fun _ => continuous_apply _

def periodic3 (hm : 0 < M) (p : Marked M L) : Path3 :=
  fun i => ⟨occ p.1 (Thin.rotation hm i p.2) % 3,Nat.mod_lt _ (by decide)⟩

def share (w : (Fin L → Fin M) → ℝ) (p : Marked M L) := w p.1/M

theorem share_nn (h : StrongCircle M L H c w) (p : Marked M L) : 0 ≤ share w p :=
  div_nonneg (h.nn p.1) (Nat.cast_nonneg M)

theorem share_sum (h : StrongCircle M L H c w) : ∑ p, share w p = 1 := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast h.grid.ne'
  rw [Fintype.sum_prod_type]
  simp only [share,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hm,h.mass]

def mixture (hm : 0 < M) (w : (Fin L → Fin M) → ℝ) : Measure Path3 :=
  ∑ p, ENNReal.ofReal (share w p) • Measure.dirac (periodic3 hm p)

theorem mix_prob (h : StrongCircle M L H c w) :
    IsProbabilityMeasure (mixture h.grid w) := by
  constructor
  rw [mixture,sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (s:=univ) (fun p _ => share_nn h p),
    share_sum h,ENNReal.ofReal_one]

def approx (h : StrongCircle M L H c w) : ProbabilityMeasure Path3 :=
  ⟨mixture h.grid w,mix_prob h⟩

theorem mix_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : StrongCircle M L H c w) (F : Path3 → E) :
    ∫ X, F X ∂(approx h : Measure Path3) =
      ∑ p, share w p • F (periodic3 h.grid p) := by
  change (∫ X, F X ∂mixture h.grid w) = _
  rw [mixture,integral_finsetSum_measure]
  · exact sum_congr rfl fun p _ => by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (share_nn h _)]
  · exact fun p _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem roll_lift (hm : 0 < M) (p : Marked M L) (k : ℤ) :
    roll k (periodic3 hm p) = periodic3 hm (p.1,Thin.rotation hm k p.2) := by
  funext i
  have he : Thin.rotation hm (i+k) p.2 = Thin.rotation hm i (Thin.rotation hm k p.2) := by
    rw [Thin.rotation,Thin.rotation,Thin.rotation,residue_eq,
      show (p.2.val:ℤ)+(i+k) = (p.2.val:ℤ)+k+i by ring,add_sub_add_right_eq_sub,residue_val]
    exact Int.dvd_self_sub_emod
  simp only [roll,periodic3,he]

theorem mix_invariant (h : StrongCircle M L H c w) (k : ℤ) :
    (approx h).map (roll k) = approx h := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (mixture h.grid w).map _ = _
  ext S hS
  rw [Measure.map_apply (roll_cont k).measurable hS]
  change mixture h.grid w _ = mixture h.grid w S
  rw [mixture,sum_apply,sum_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  let e := Equiv.ofBijective _ (Thin.rotation_inj h.grid k).bijective_of_finite
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have he : periodic3 h.grid (x,j) ∈ roll k ⁻¹' S ↔ periodic3 h.grid (x,e j) ∈ S := by
    change roll k (periodic3 h.grid (x,j)) ∈ S ↔ _
    rw [roll_lift]; rfl
  by_cases ha : periodic3 h.grid (x,j) ∈ roll k ⁻¹' S
  · simp [share,ha,he.mp ha]
  · simp [share,Measure.dirac_apply,ha,mt he.mpr ha]

end Mimics.Quad
