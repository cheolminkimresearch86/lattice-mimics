module

public import Mimics.PathErgodic

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {ha : 0 < a} {Q : Measure Counts} {η : Measure ℝ}

theorem phase_bound (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) :
    ∃ K : ℝ, ∀ θ ∈ Set.Ico (0:ℝ) 1, ∀ N : Counts, (∀ j, N j ≤ 2) →
    ‖(grid ha θ N).factorialSum F‖ ≤ K := by
  let G := dilated F a ha
  let C := decayCost G
  have hc : 0 ≤ C := decayCost_nn _
  have hs := (((summable_radial r).mul_left ((1+(1:ℝ))^(2*r))).mul_left C).mul_left ((2:ℝ)^r)
  refine ⟨∑' i : Sites r, (2:ℝ)^r * (C * ((1+1)^(2*r) * radial (vec i))),fun θ hθ N hn => ?_⟩
  have hx : ‖(fun _ : Fin r => θ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simpa only [Real.norm_eq_abs,abs_of_nonneg hθ.1] using hθ.2.le
  have ht := factorial_grouped ha θ N F (bounded_series ha θ F hn)
  simp only [nsmul_eq_mul] at ht
  rw [←ht.tsum_eq]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans (ht.summable.norm.tsum_le_tsum ?_ hs)
  intro u
  rw [norm_mul,Complex.norm_natCast]
  refine mul_le_mul (by exact_mod_cast mult_cap hn u) ?_ (norm_nonneg _) (by positivity)
  change ‖F (Sampling.loc a θ u)‖ ≤ _
  rw [loc_eq]
  exact (radial_bound G _).trans
    (mul_le_mul_of_nonneg_left (radial_translate _ (vec u) hx) hc)

theorem phase_sums [IsProbabilityMeasure Q] [IsProbabilityMeasure η]
    (hB : 0 < B) (hm : ∀ θ : ℝ, Mimic B (fixed ha θ Q)) :
    ∀ᵐ C ∂physical ha (η.prod Q), ∀ (n : ℕ) (F : SchwartzMap (Coordinates n) ℂ),
      Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1)) := by
  have hf : ∀ᵐ C ∂physical ha (η.prod Q), Tail.weightSum C < ∞ := by
    have hm' : MeasurableSet {C | Tail.weightSum C < ∞} :=
      measurableSet_lt Tail.measurable_weightSum measurable_const
    apply (ae_map_iff (grid_measurable ha).aemeasurable hm').mpr
    apply (Measure.ae_prod_iff_ae_ae ((grid_measurable ha) hm')).mpr
    refine ae_of_all _ fun θ => ?_
    let _ := (hm θ).1
    have h := Tail.weightSum_moment hB zero_lt_one ((hm θ).2 1 le_rfl)
    simp only [pow_one] at h
    exact (embedding_grid ha θ).ae_map_iff.mp (ae_lt_top Tail.measurable_weightSum h.ne)
  filter_upwards [hf] with C hC
  let _ := Tail.temperate_of_weightSum hC
  exact fun _ F => C.summable_factorial F

end Mimics.Quad
