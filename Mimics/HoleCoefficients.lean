module

public import Mimics.HoleSection
public import Mimics.HoleSeries

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
variable {ι : Type} (g : ℝ → ℝ) (b : HilbertBasis ι ℂ Band) (s : Finset ι)

def coeff (r : ℕ) := ∫ x : Coordinates r, pack g x * (block (column b s) x).det

def target (r : ℕ) := ∫ x : Coordinates r, pack g x * (sineDensity x : ℂ)

def Signs (g : ℝ → ℝ) := ∀ r : ℕ, 0 < r → 0 ≤ (target g r).re

theorem pack_int (hg : Integrable g) (r : ℕ) : Integrable (@pack r g) :=
  Integrable.fintype_prod (f := fun _ : Fin r => fun x => (g x : ℂ))
    (μ := fun _ => volume) (fun _ => hg.ofReal)

theorem coeff_bound (hg : Integrable g) (r : ℕ) :
    ‖coeff g b s r‖ ≤ (∫ x, ‖g x‖)^r := by
  have hi := (pack_int g hg r).mul_bdd (section_cont (r := r) b s).aestronglyMeasurable
    (c := 1) (ae_of_all _ (section_bound b s))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
    (pack_int g hg r).norm (fun x => ?_)).trans ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (section_bound b s _)
  · simp only [pack,norm_prod,Complex.norm_real]
    rw [integral_fintype_prod_volume_eq_prod (ι := Fin r) (E := fun _ => ℝ)
      (fun _ x => ‖g x‖)]
    simp

theorem coeff_limit [Countable ι] (hg : Integrable g) (r : ℕ) :
    Tendsto (fun s => coeff g b s r) atTop (𝓝 (target g r)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x : Coordinates r => ‖pack g x‖)
    (Eventually.of_forall fun t => (pack_int g hg r).aestronglyMeasurable.mul
      (section_cont b t).aestronglyMeasurable) ?_ (pack_int g hg r).norm ?_
  · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (section_bound b t _)
  · exact ae_of_all _ fun x => (section_limit b x).const_mul _


theorem coeff_zero (hg : Integrable g) : coeff g b s 0 = 1 := by
  rw [coeff,determinant_integral g _ (term_int b s hg)]
  simp

variable [DecidableEq ι]

theorem coeff_det (hg : Integrable g) (t : ℂ) :
    (1 + t • compress g (column b s)).det =
      ∑ r ∈ range (Fintype.card s + 1), (coeff g b s r / (r.factorial:ℂ)) * t^r := by
  rw [principal_sum, ← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset s)))
     (t := range (Fintype.card s + 1)) (g := Finset.card)
     (fun I _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ I)))]
  refine sum_congr rfl fun r _ => ?_
  rw [coeff,determinant_integral g _ (term_int b s hg),coeff_minor,sum_mul]
  refine sum_congr rfl fun I hI => ?_
  rw [(mem_filter.mp hI).2]

theorem positive_path [Countable ι] (hg : Integrable g) (hp : Signs g) {T : ℝ} (ht : 0 < T) :
    ∀ᶠ t : Finset ι in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ T →
      (1 + (u:ℂ) • compress g (column b t)).det ≠ 0 := by
  have hp' (r : ℕ) : 0 ≤ (target g r).re := by
    rcases r.eq_zero_or_pos with h|h
    · subst r
      have he : target g 0 = 1 := tendsto_nhds_unique (coeff_limit g b hg 0)
        (tendsto_const_nhds.congr (fun i => (coeff_zero g b i hg).symm))
      simp [he]
    · exact hp r h
  have hh := cost_limit ht.le (fun t => coeff_bound g b t hg) (coeff_limit g b hg) hp'
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with t hs
  intro u hu hu'
  rw [coeff_det g b t hg]
  exact positive_series hu hu' (coeff_bound g b t hg) (coeff_zero g b t hg) hs _

end Mimics.Hole
