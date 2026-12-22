module

public import Mimics.AnchorSpan

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts}
abbrev Coeff := Piece → ℝ
def base (c : Coeff) (N : Counts) : ℝ := ∑ S : Piece,
  (Binary.occupied S.val).indicator (fun _ => c S) N

def size (c : Coeff) := ∑ S, |c S|

def balanced (P : Measure Counts) (c : Coeff) := (∑ S, c S • moment P S) = 0

theorem base_meas (c : Coeff) : Measurable (base c) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator (Binary.occupied_meas _)

theorem base_bound (c : Coeff) (N : Counts) : |base c N| ≤ size c := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  by_cases h : N ∈ Binary.occupied S.val <;> simp [h]

theorem size_nn (c : Coeff) : 0 ≤ size c := sum_nonneg fun _ _ => abs_nonneg _

theorem base_int (c : Coeff) [IsFiniteMeasure P] : Integrable (base c) P := by
  refine (integrable_const (size c)).mono' (base_meas c).aestronglyMeasurable ?_
  exact ae_of_all _ fun N => by rw [Real.norm_eq_abs]; exact base_bound c N

variable {c : Coeff}

theorem base_zero [IsFiniteMeasure P] (h : balanced P c) : (∫ N, base c N ∂P) = 0 := by
  have he := congrFun h none
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,moment] at he
  unfold base
  rw [integral_finsetSum _ (fun S _ => (integrable_const _).indicator (Binary.occupied_meas S.val))]
  convert he using 1
  apply sum_congr rfl
  intro S _
  rw [integral_indicator_const _ (Binary.occupied_meas _),smul_eq_mul,mul_comm]

theorem base_site_zero [IsFiniteMeasure P] (h : balanced P c) (i : ℤ) :
    (∫ N in Binary.occupied {i}, base c N ∂P) = 0 := by
  have he := congrFun h (some i)
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,moment] at he
  unfold base
  rw [integral_finsetSum _ (fun S _ => (integrable_const _).indicator (Binary.occupied_meas S.val))]
  convert he using 1
  apply sum_congr rfl
  intro S _
  rw [integral_indicator_const _ (Binary.occupied_meas _),smul_eq_mul,mul_comm,Measure.real,
    Measure.restrict_apply (Binary.occupied_meas _)]
  rw [show Binary.occupied S.val ∩ Binary.occupied {i} = Binary.occupied (insert i S.val) by
    ext N; simp [Binary.occupied,and_comm]]
  rfl

def word (U : Finset ℤ) : Counts := fun i => if i ∈ U then 1 else 0

theorem determined {N M : Counts} (c : Coeff) (h : ∀ i ∈ triple, N i = M i) :
    base c N = base c M := by
  refine sum_congr rfl fun S _ => ?_
  have he : N ∈ Binary.occupied S.val ↔ M ∈ Binary.occupied S.val := by
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h i (mem_powerset.mp S.property hi)]
  by_cases hN : N ∈ Binary.occupied S.val
  · rw [Set.indicator_of_mem hN,Set.indicator_of_mem (he.mp hN)]
  · rw [Set.indicator_of_notMem hN,Set.indicator_of_notMem (he.not.mp hN)]

theorem coefficients_zero (hz : ∀ S : Piece, base c (word S.val) = 0) (S : Piece) :
    c S = 0 := by
  suffices ∀ (T : Finset ℤ) (ht : T ∈ triple.powerset), c ⟨T,ht⟩ = 0 from this S.val S.property
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht
    let U : Piece := ⟨T,ht⟩
    have he := hz U
    unfold base at he
    rw [sum_eq_single U] at he
    · have hmem : word U.val ∈ Binary.occupied U.val := fun j hj => by simp [word,hj]
      rw [Set.indicator_of_mem hmem] at he
      exact he
    · intro V _ hn
      by_cases hv : word U.val ∈ Binary.occupied V.val
      · have hh : V.val ⊆ T := fun i hi => by simpa [word,U] using hv i hi
        rw [Set.indicator_of_mem hv]
        exact ih V.val (Finset.ssubset_iff_subset_ne.mpr ⟨hh,fun he => hn (Subtype.ext he)⟩) V.property
      · exact Set.indicator_of_notMem hv _
    · simp

end Mimics.Coupling
