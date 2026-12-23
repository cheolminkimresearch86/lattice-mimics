module
public import Revision.FiniteBand
@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped FourierTransform ContDiff
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1200000
variable {R γ d : ℝ} {g : ℝ → ℝ}

def product (R γ : ℝ) (g : ℝ → ℝ) (x : ℝ) := ((limit R γ x ^ 2*g x:ℝ):ℂ)
def polynomialProduct (R γ : ℝ) (g : ℝ → ℝ) (m : ℕ) (x : ℝ) := ((approx R γ m x ^ 2*g x:ℝ):ℂ)

theorem base_cont (hg : SpanR d g) : Continuous g := by
  obtain ⟨f,hf,_⟩ := hg
  have he : g = fun x => (f x).re := by ext x; rw [hf]; rfl
  rw [he]
  exact Complex.continuous_re.comp f.continuous

theorem base_moment (hg : SpanR d g) (k : ℕ) :
    Integrable (fun x => ‖x‖^k*|g x|) := by
  obtain ⟨f,hf,_⟩ := hg
  have h := f.integrable_pow_mul volume k
  simpa only [hf,Complex.norm_real,Real.norm_eq_abs] using h

theorem product_cont (hg : SpanR d g) : Continuous (product R γ g) := by
  have := base_cont hg
  unfold product limit
  fun_prop

theorem product_bound (R γ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    ‖product R γ g x‖ ≤ ceiling R γ^2*|g x| := by
  rw [product,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (limit_bound _ _ _) _) (abs_nonneg _)

theorem product_moment (R γ : ℝ) (hg : SpanR d g) (k : ℕ) :
    Integrable (fun x => ‖x‖^k*‖product R γ g x‖) := by
  refine ((base_moment hg k).const_mul (ceiling R γ^2)).mono'
    (((continuous_id.norm.pow k).mul (product_cont hg).norm).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k*‖product R γ g x‖),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (product_bound _ _ _ _) (by positivity)

theorem product_integrable (R γ : ℝ) (hg : SpanR d g) : Integrable (product R γ g) := by
  rw [←integrable_norm_iff (product_cont hg).aestronglyMeasurable]
  simpa using product_moment R γ hg 0

theorem partial_width (R : ℝ) (hγ : 0 < γ) (hg : SpanR d g) {m : ℕ} (hm : 0 < m) :
    ∃ f : SchwartzMap ℝ ℂ, (⇑f = polynomialProduct R γ g m) ∧ ∀ ξ : ℝ, d+γ/π < |ξ| → (𝓕 f) ξ = 0 := by
  obtain ⟨f,hf,hw⟩ := squared_band (R:=R) hg hγ hm
  exact ⟨f,funext hf,hw⟩

theorem integral_limit (R : ℝ) (hγ : 0 < γ) (hg : SpanR d g) :
    Tendsto (fun m => ∫ x, ‖product R γ g x - polynomialProduct R γ g m x‖) atTop (𝓝 0) := by
  have ht : Integrable (fun x => 2*ceiling R γ^2 * |g x|) := by
    simpa only [pow_zero,one_mul] using (base_moment hg 0).const_mul (2*ceiling R γ^2)
  rw [←integral_zero ℝ ℝ (μ:=volume)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ ht
  · filter_upwards with x
    have h := ((pointwise R γ x).pow 2).mul_const (g x)
    have hp : Tendsto (fun m => polynomialProduct R γ g m x) atTop (𝓝 (product R γ g x)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp h
    simpa only [sub_self,norm_zero] using (hp.const_sub (product R γ g x)).norm
  · filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨f,hf,_⟩ := partial_width R hγ hg hm
    rw [←hf]
    exact ((product_cont hg).sub f.continuous).norm.aestronglyMeasurable
  · filter_upwards [uniform_ceiling R γ] with m hm
    filter_upwards with x
    rw [norm_norm]
    have hp : ‖polynomialProduct R γ g m x‖ ≤ ceiling R γ ^2 * |g x| := by
      rw [polynomialProduct,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm x) _) (abs_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (product_bound _ _ _ _) hp).trans (by linarith))

theorem uniform_bound {f h : ℝ → ℂ} (hf : Integrable f) (hh : Integrable h)
    (ξ : ℝ) : dist (𝓕 f ξ) (𝓕 h ξ) ≤ ∫ x, ‖f x-h x‖ := by
  let e := fun x : ℝ => Work2.modulation x (-ξ)
  have he : Continuous e := by unfold e Work2.modulation;fun_prop
  have hn (x : ℝ) : ‖e x‖ = 1 := Work2.norm_modulation _ _
  have hh' (u : ℝ → ℂ) : 𝓕 u ξ = ∫ x, e x * u x := by
    rw [fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul,show -2*π*x*ξ = 2*π*x*(-ξ) by ring]
    rfl
  have hb : ∀ᵐ x ∂volume, ‖e x‖ ≤ 1 := ae_of_all _ fun x => (hn x).le
  rw [dist_eq_norm,hh',hh',← integral_sub (hf.bdd_mul he.aestronglyMeasurable hb)
    (hh.bdd_mul he.aestronglyMeasurable hb)]
  apply (norm_integral_le_integral_norm _).trans
  simp only [←mul_sub,norm_mul,hn,one_mul,le_refl]

theorem transform_uniform (R : ℝ) (hγ : 0 < γ) (hg : SpanR d g) :
    TendstoUniformly (fun m => 𝓕 (polynomialProduct R γ g m)) (𝓕 (product R γ g)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,(integral_limit R hγ hg).eventually
    (gt_mem_nhds hε)] with m hm he ξ
  obtain ⟨f,hf,_⟩ := partial_width R hγ hg hm
  exact (uniform_bound (product_integrable R γ hg) (by rw [←hf];exact f.integrable) ξ).trans_lt he
end Mimics.Pattern.FixedRadius
