module

public import Mimics.AlignedSquares
public import Work2.Phase

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {J : Measure Joint} [IsProbabilityMeasure J]
  {ha : 0 < a}

theorem positive_mean (g : Envelope B 1) : refMean (g.test 0 0) ≠ 0 := by
  let F := g.test 0 0
  have ht (x : Coordinates 1) : F x = (g.w (x 0) : ℂ) := by
    simp [F,g.test_apply]
  have hs (x : Coordinates 1) : sineDensity x = 1 := by
    change (rows x).det = 1
    rw [Matrix.det_unique,rows,Matrix.of_apply]
    simp
  have hp : 0 < (∫ x, (F x).re) := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (Complex.continuous_re.comp F.continuous) F.integrable.re
    · intro x; change 0 ≤ (F x).re; rw [ht,Complex.ofReal_re]; exact g.nn _
    · change (F 0).re ≠ 0
      rw [ht,Complex.ofReal_re]
      exact (zero_lt_one.trans_le (g.cover _ (by simp))).ne'
  have he : (∫ x, (F x).re) = (∫ x, F x).re := integral_re F.integrable
  rw [he] at hp
  unfold refMean
  simp_rw [hs,Complex.ofReal_one,mul_one]
  exact fun he => hp.ne' (by rw [show (∫ x, F x) = 0 from he];rfl)

def vacant : Set Joint := {p | ∀ j, p.2 j = 0}

theorem vacant_meas : MeasurableSet vacant := by
  simp only [vacant,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun ((measurable_pi_apply j).comp
    measurable_snd) measurable_const

theorem vacant_stat (ha : 0 < a) {p : Joint} (hp : p ∈ vacant)
    (F : SchwartzMap (Coordinates 1) ℂ) (t : ℝ) : stat F t (seen ha p) = 0 := by
  have he (x : ℝ) : (seen ha p).mult x = 0 := by
    by_cases hx : x ∈ Set.range (site a p.1)
    · obtain ⟨j,rfl⟩ := hx
      exact (grid_at ha _ _ _).trans (hp j)
    · exact grid_off ha _ _ hx
  have : IsEmpty (Fin 1 ↪ (seen ha p).Label) :=
    ⟨fun e => (Nat.not_lt_zero _ (by simpa only [he] using (e 0).2.isLt))⟩
  exact tsum_empty

theorem occupied (d : Frame B 1 J (seen ha)) : ∀ᵐ p ∂J, ∃ j, p.2 j ≠ 0 := by
  obtain ⟨_,g,_⟩ := envelope_exists d.band 1
  let F := g.test 0 0
  have he (i : ℤ) : (∫ p, mask vacant p * centered F (loc a 0 i) (seen ha p) ∂J) =
      J.real vacant • (-refMean F) := by
    rw [← setIntegral_const (μ := J) (s := vacant),← integral_indicator vacant_meas]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ vacant
    · rw [mask,Set.indicator_of_mem hp,Set.indicator_of_mem hp,one_mul,centered,
        vacant_stat ha hp,zero_sub]
    · rw [mask,Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,zero_mul]
  have hh := (any_multiplier d.meas ha d.band d.order d.one d.two g
    (g.test_box 0 0) 0 (mask_L2 (P := J) vacant_meas).1).1
  change Summable (fun i => ‖∫ p, mask vacant p * centered F (loc a 0 i) (seen ha p) ∂J‖^2) at hh
  simp_rw [he] at hh
  have hz := (summable_const_iff _).mp hh
  have hm : J.real vacant = 0 := by
    have ht := smul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    exact ht.resolve_right (neg_ne_zero.mpr (positive_mean g))
  rw [ae_iff]
  simpa only [not_exists,not_not,vacant] using ((measureReal_eq_zero_iff (measure_ne_top J vacant)).mp hm)

end Mimics.Alignment
