module

public import Mimics.HoleCoefficients

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2

/-- The unit-width Paley–Wiener space parametrized by its L² spectrum.
Here plane x is ξ ↦ exp(2πi ξx), so the spectral density is the conjugate of h. -/
def PW (u : ℝ → ℂ) : Prop := ∃ h : Band, ∀ x, ⟪h,plane x⟫_ℂ = u x

def energy (g : ℝ → ℝ) (u : ℝ → ℂ) := ∫ x, g x * ‖u x‖^2

theorem pw_int {g : ℝ → ℝ} (hg : Integrable g) {u : ℝ → ℂ} (hu : PW u) :
    Integrable (fun x => g x * ‖u x‖^2) := by
  obtain ⟨h,hh⟩ := hu
  simp_rw [← hh]
  refine hg.mul_bdd ((continuous_const.inner (𝕜 := ℂ) plane_cont).norm.pow 2).aestronglyMeasurable
    (c := ‖h‖^2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa using norm_inner_le_norm (𝕜 := ℂ) h (plane x)) 2

theorem hermitian {ι : Type} (g : ℝ → ℝ) (v : ι → ℝ → ℂ) :
    (compress g v).IsHermitian := by
  ext i j
  change conj (∫ x, term g v j i x) = ∫ x, term g v i j x
  rw [← integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp [term,mul_comm]

theorem diagonal_energy {ι : Type} (g : ℝ → ℝ) (v : ι → ℝ → ℂ) (i : ι) :
    (compress g v i i).re = energy g (v i) := by
  simp only [compress,of_apply,term,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re,energy]

theorem unit_energy {g : ℝ → ℝ} (hg : Integrable g) (hs : Signs g) (h : Band) (hu : ‖h‖ = 1) :
    0 ≤ energy g (fun x => ⟪h,plane x⟫_ℂ) := by
  classical
  have ho : Orthonormal ℂ (Subtype.val : ({h} : Set Band) → Band) := by
    constructor
    · rintro ⟨j,hj⟩
      exact (show j = h from hj).symm ▸ hu
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
  obtain ⟨w,b,hw,hb⟩ := ho.exists_hilbertBasis_extension
  let _ := basis_count b
  let i : w := ⟨h,hw (Set.mem_singleton h)⟩
  let E := energy g (fun x => ⟪h,plane x⟫_ℂ)
  change 0 ≤ E
  by_contra! hn
  have ht : 0 < 2 / -E := div_pos (by norm_num) (neg_pos.mpr hn)
  obtain ⟨s,hp,hm⟩ := ((positive_path g b hg hs ht).and (eventually_ge_atTop {i})).exists
  let j : s := ⟨i,hm (mem_singleton_self _)⟩
  have hq := diag_barrier (hermitian g (column b s)) ht hp j
  rw [diagonal_energy,show column b s j = fun x => ⟪h,plane x⟫_ℂ by
    funext x;rw [column,hb]] at hq
  change 0 ≤ 1 + 2 / -E * E at hq
  rw [div_mul_eq_mul_div,mul_div_assoc,div_neg,div_self hn.ne] at hq
  norm_num at hq

theorem compression_sign {g : ℝ → ℝ} (hg : Integrable g) (hs : Signs g)
    {u : ℝ → ℂ} (hu : PW u) : 0 ≤ energy g u := by
  obtain ⟨h,hh⟩ := hu
  by_cases hz : h = 0
  · simp [energy,← hh,hz]
  have hn := norm_pos_iff.mpr hz
  let y : Band := ‖h‖⁻¹ • h
  have hy : ‖y‖ = 1 := by rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hn.ne']
  have he (x) : ‖u x‖^2 = ‖h‖^2 * ‖⟪y,plane x⟫_ℂ‖^2 := by
    rw [← hh,← mul_pow,← Real.norm_of_nonneg (norm_nonneg h),← norm_smul,
      ← inner_smul_left_eq_smul]
    simp [y,smul_smul,hn.ne']
  simp only [energy,he,mul_left_comm (g _) (‖h‖^2),integral_const_mul]
  exact mul_nonneg (sq_nonneg _) (unit_energy hg hs y hy)


end Mimics.Hole

namespace Mimics
theorem lemma_3_2 {g : ℝ → ℝ} (hg : Integrable g) (hs : Hole.Signs g) {u : ℝ → ℂ}
    (hu : Hole.PW u) :
    Integrable (fun x => g x * ‖u x‖^2) ∧ 0 ≤ ∫ x, g x * ‖u x‖^2 :=
  ⟨Hole.pw_int hg hu,Hole.compression_sign hg hs hu⟩
end Mimics
