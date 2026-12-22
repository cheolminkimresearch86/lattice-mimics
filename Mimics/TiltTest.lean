module

public import Mimics.AnchorUnfold
public import Mimics.TiltBalance
public import Mimics.PhaseFlow

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {r : ℕ} {a B : ℝ} {P : Measure Counts}
  (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) (c : Coeff)

theorem centered_read (j : ℤ) (θ : ℝ) (N : Counts) :
    readTest ha F (θ+j) (shift j N) = readTest ha F θ N := by
  have he : grid ha (θ+j) (shift j N) = grid ha θ N := by
    rw [grid_shift]
    change (grid ha (θ+j) N).translate _ = _
    rw [translate_grid,show θ+j+ -a*j/a = θ by field_simp; ring]
  rw [readTest,readTest,he]

theorem score_term_test (hp : Sampled a P) (j : ℤ) (θ : ℝ) :
    (∫ N, (termScore c j θ N:ℂ) * readTest ha F θ N ∂P) =
    weighted ha F c P (θ+j) := by
  rw [weighted,←reindex hp j (fun N => (base c N:ℂ) * readTest ha F (θ+j) N),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with N
  rw [termScore,centered_read,Complex.ofReal_mul,mul_assoc]

theorem score_read (hp : Sampled a P) {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    (∫ N, (score c θ N:ℂ) * readTest ha F θ N ∂P) =
      ∑' j : ℤ, weighted ha F c P (θ+j) := by
  let t (j : ℤ) (N : Counts) := (termScore c j θ N:ℂ) * readTest ha F θ N
  have hi := read_int ha F hp θ
  have hh (j) : Integrable (t j) P := by
    apply hi.bdd_mul (c:=termCost c j)
      (Complex.continuous_ofReal.measurable.comp (term_score_section c θ j)).aestronglyMeasurable
    filter_upwards with N
    rw [Function.comp_apply,Complex.norm_real]
    exact termScore_bound c ht j N
  have hs : Summable (fun j => ∫ N, ‖t j N‖ ∂P) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((cost_summable c).mul_right (∫ N, ‖readTest ha F θ N‖ ∂P))
    intro j
    rw [←integral_const_mul]
    refine integral_mono (hh j).norm (hi.norm.const_mul _) fun N => ?_
    unfold t
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (termScore_bound c ht j N) (norm_nonneg _)
  have he (N) : (score c θ N:ℂ) * readTest ha F θ N = ∑' j, t j N := by
    rw [score,Complex.ofReal_tsum,←tsum_mul_right]
  simp_rw [he]
  rw [←integral_tsum_of_summable_integral_norm hh hs]
  exact tsum_congr fun j => score_term_test ha F c hp j θ

def rawTest (p : Joint) := readTest ha F p.1 p.2
def jointScore (p : Joint) := score c p.1 p.2

theorem joint_bound [IsProbabilityMeasure P] :
    ∀ᵐ p ∂uniform.prod P, ‖(jointScore c p:ℂ)‖ ≤ ceiling c := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae Alignment.uniform_phase.2] with p ht
  rw [jointScore,Complex.norm_real,Real.norm_eq_abs]
  exact score_bound c ht _

theorem joint_meas : Measurable (jointScore c) := score_meas c

theorem score_test_int [IsProbabilityMeasure P] (hi : Integrable (rawTest ha F) (uniform.prod P)) :
    Integrable (fun p => (jointScore c p:ℂ) * rawTest ha F p) (uniform.prod P) :=
  hi.bdd_mul (Complex.continuous_ofReal.measurable.comp (joint_meas c)).aestronglyMeasurable
    (joint_bound c)

theorem all_orders (hu : a < 1) (hw : a*(1+B) ≤ 1) (hp : Sampled a P)
    (hr : 0 < r) (hf : Box B F) (hi : Integrable (rawTest ha F) (uniform.prod P)) :
    (∫ p, (jointScore c p:ℂ) * rawTest ha F p ∂uniform.prod P) = 0 := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  rw [integral_prod _ (score_test_int ha F c hi)]
  refine Eq.trans ?_ (weighted_zero ha F c hu hw hp hr hf)
  rw [←integrate_lattice (weighted_int_all ha F c hp)]
  exact integral_congr_ae (Alignment.uniform_phase.2.mono fun _ ht => score_read ha F c hp ht)

end Mimics.Coupling
