module

public import Mimics.Lemma32

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform
theorem PW.sub {u v : ℝ → ℂ} (h : PW u) (k : PW v) : PW (fun x => u x - v x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a-b,fun x => by rw [inner_sub_left,ha,hb]⟩

theorem PW.scale {u : ℝ → ℂ} (h : PW u) (c : ℂ) : PW (fun x => c * u x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨conj c • a,fun x => by simp [inner_smul_left,ha]⟩

theorem osc_add (a b x : ℝ) : modulation (a+b) x = modulation a x * modulation b x := by
  unfold modulation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem osc_diff (t x y : ℝ) : modulation t (x-y) = modulation t x * conj (modulation t y) := by
  rw [mul_comm,W8.modulation_product]

theorem window_vector {d t : ℝ} (hd : 0 < d) (ht : |t| + d/2 ≤ 1/2) (s : ℝ) :
    PW (fun x => modulation t x * (sineKernel (d*(x-s)) : ℂ)) := by
  let a := d * (-(1/2)) + t
  let b := d * (1/2) + t
  let S := Set.Ioc a b
  have hab : a ≤ b := by unfold a b;linarith
  have he : S ⊆ Set.Ioc (-(1/2)) (1/2) :=
    Set.Ioc_subset_Ioc (by unfold a;linarith [neg_le_abs t]) (by unfold b;linarith [le_abs_self t])
  let w := S.indicator (fun ξ => modulation (ξ - t) s)
  have hm : MemLp w 2 bandMeasure := by
    have hh : Continuous (fun ξ => modulation (ξ - t) s) := by unfold modulation;fun_prop
    refine MemLp.of_bound (hh.measurable.indicator measurableSet_Ioc).aestronglyMeasurable 1
      (ae_of_all _ fun ξ => ?_)
    by_cases h : ξ ∈ S <;> simp [w,h]
  suffices PW (fun x => (d:ℂ) * (modulation t x * (sineKernel (d*(x-s)) : ℂ))) by
    have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simpa only [inv_mul_cancel_left₀ hn] using this.scale (d:ℂ)⁻¹
  refine ⟨hm.toLp w,fun x => ?_⟩
  let f := fun ξ => modulation ξ x * conj (modulation (ξ-t) s)
  have hh : ⟪hm.toLp w,plane x⟫_ℂ = ∫ ξ, S.indicator f ξ ∂bandMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp,(plane_mem x).coeFn_toLp] with ξ h1 h2
    rw [RCLike.inner_apply,plane,h1,h2]
    by_cases h : ξ ∈ S <;> simp [w,f,h]
  rw [hh,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset he,
    ← intervalIntegral.integral_of_le hab]
  unfold a b
  dsimp only
  rw [← intervalIntegral.smul_integral_comp_mul_add f d t,Complex.real_smul,
    ← box_modulation,intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [f,add_sub_cancel_right,osc_add]
  rw [mul_comm (modulation (d*ξ) x),mul_assoc,← osc_diff]
  congr 1
  unfold modulation
  congr 2
  push_cast
  ring


end Mimics.Hole
