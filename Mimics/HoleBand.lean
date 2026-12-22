module

public import Mimics.Density
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2
abbrev Band := Lp ℂ 2 bandMeasure

theorem countable_band : SecondCountableTopology Band := by
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

theorem plane_mem (x : ℝ) : MemLp (fun t => modulation t x) 2 bandMeasure := by
  refine MemLp.of_bound (by unfold modulation; fun_prop) 1 (ae_of_all _ fun t => ?_)
  exact (Complex.norm_exp_ofReal_mul_I _).le

def plane (x : ℝ) : Band := (plane_mem x).toLp _

theorem pair (x y : ℝ) : ⟪plane y,plane x⟫_ℂ = (sineKernel (x-y) : ℂ) := by
  rw [L2.inner_def,← box_modulation]
  apply integral_congr_ae
  filter_upwards [(plane_mem x).coeFn_toLp,(plane_mem y).coeFn_toLp] with t hx hy
  rw [plane,plane,RCLike.inner_apply,hx,hy,mul_comm,W8.modulation_product]

@[simp] theorem plane_norm (x : ℝ) : ‖plane x‖ = 1 := by
  have h := pair x x
  rw [inner_self_eq_norm_sq_to_K, sub_self,sineKernel_zero] at h
  have he : ‖plane x‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact h
  nlinarith [norm_nonneg (plane x)]

theorem plane_cont : Continuous plane := by
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous (fun x : ℝ => Real.sqrt (1 + 1 - 2 * sineKernel (a-x))) := by
    have he : Continuous sineKernel := by
      rw [show sineKernel = fun x => Real.sinc (Real.pi*x) by
        funext x
        by_cases h : x = 0
        · simp [h]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_pos.ne' h),sineKernel_of_ne_zero h]]
      fun_prop
    fun_prop
  have hh := hc.tendsto a
  simp only [sub_self,sineKernel_zero] at hh
  norm_num at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ),plane_norm,plane_norm,pair]
  congr 1
  simp only [Complex.ofReal_re, RCLike.re_to_complex]
  ring


theorem basis_count {ι : Type} (b : HilbertBasis ι ℂ Band) : Countable ι := by
  let := countable_band
  let s (i : ι) := Metric.ball (b i) (1/2)
  have hd : Set.univ.PairwiseDisjoint s := by
    intro i _ j _ h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh := dist_triangle_right (b i) (b j) x
    have hr : dist (b i) (b j) < 1 := by
      rw [dist_comm (b i) x,dist_comm (b j) x] at hh
      change dist x (b i) < 1/2 at hx
      change dist x (b j) < 1/2 at hy
      linarith
    have hv : ⟪b i,b j⟫_ℂ = 0 := b.orthonormal.2 h
    rw [dist_eq_norm] at hr
    have he := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [hv,b.orthonormal.1 i,b.orthonormal.1 j,map_zero] at he
    nlinarith [norm_nonneg (b i - b j)]
  exact Set.countable_univ_iff.mp (hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun i _ => ⟨b i,Metric.mem_ball_self (by norm_num)⟩))

end Mimics.Hole
