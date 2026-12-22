module

public import Mimics.HoleBand
public import Mimics.HoleSpectral

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
open scoped ComplexOrder
namespace Mimics.Hole
variable {ι : Type} (b : HilbertBasis ι ℂ Band) (s : Finset ι) {r : ℕ}

def column (j : s) (x : ℝ) : ℂ := ⟪b j,plane x⟫_ℂ

theorem col_cont (j : s) : Continuous (column b s j) :=
  continuous_const.inner plane_cont

theorem col_le (j : s) (x : ℝ) : ‖column b s j x‖ ≤ 1 := by
  simpa [column,b.orthonormal.1 j] using norm_inner_le_norm (𝕜 := ℂ) (b j) (plane x)

theorem col_sq (x : ℝ) : ∑ j : s, ‖column b s j x‖^2 ≤ 1 := by
  have h := b.orthonormal.sum_inner_products_le (s := s) (plane x)
  rw [plane_norm,one_pow,← sum_finset_coe] at h
  exact h

theorem section_bound (x : Coordinates r) : ‖(block (column b s) x).det‖ ≤ 1 := by
  let V := Matrix.of fun i j => column b s j (x i)
  have h : block (column b s) x = V * Vᴴ := by
    ext i j
    simp [V,block,Matrix.mul_apply]
  refine gram_det (h.symm ▸ posSemidef_self_mul_conjTranspose V) fun i => ?_
  simpa only [block,of_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re] using col_sq b s (x i)

theorem section_limit (x : Coordinates r) :
    Tendsto (fun t : Finset ι => (block (column b t) x).det) atTop (𝓝 (sineDensity x : ℂ)) := by
  let K : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => Work2.sineKernel (x i - x j)
  have ht : Tendsto (fun t : Finset ι => block (column b t) x) atTop (𝓝 (K.map Complex.ofReal)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto _ _ (𝓝 (Work2.sineKernel (x i - x j) : ℂ))
    rw [← pair]
    refine (b.hasSum_inner_mul_inner (plane (x j)) (plane (x i))).congr' ?_
    refine Eventually.of_forall fun t => ?_
    simp only [block, of_apply,column, inner_conj_symm]
    rw [← sum_finset_coe]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hd : (K.map Complex.ofReal).det = (sineDensity x : ℂ) :=
    (RingHom.map_det Complex.ofRealHom K).symm
  rw [← hd]
  exact (continuous_id.matrix_det.tendsto _).comp ht


theorem section_cont : Continuous (fun x : Coordinates r => (block (column b s) x).det) := by
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [block, of_apply]
  exact continuous_finsetSum _ fun k _ => ((col_cont b s k).comp (continuous_apply i)).mul
    (continuous_star.comp ((col_cont b s k).comp (continuous_apply j)))

theorem term_int {g : ℝ → ℝ} (hg : Integrable g) (i j : s) :
    Integrable (term g (column b s) i j) := by
  have hc : Continuous (fun x => column b s i x * conj (column b s j x)) :=
    (col_cont b s i).mul (continuous_star.comp (col_cont b s j))
  exact hg.ofReal.mul_bdd hc.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
    rw [norm_mul,RCLike.norm_conj];exact (mul_le_of_le_one_left (norm_nonneg _) (col_le b s i x)).trans (col_le b s j x))

end Mimics.Hole
