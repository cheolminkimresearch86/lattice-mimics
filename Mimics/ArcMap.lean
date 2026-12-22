module

public import Mimics.ArcStrict
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section
noncomputable section
namespace Mimics.Spectrum
open AddCircle Set MeasureTheory Work2
open scoped InnerProductSpace Real
abbrev Circle1 := AddCircle (1:ℝ)
abbrev μ : Measure Circle1 := haarAddCircle
abbrev H := Lp ℂ 2 μ

def band (a : ℝ) := (fun x : ℝ => (x : Circle1)) '' Icc (-(a/2)) (a/2)

theorem band_meas (a : ℝ) : MeasurableSet (band a) :=
  (isCompact_Icc.image (show Continuous (fun x : ℝ => (x : Circle1)) from
    continuous_quotient_mk')).measurableSet

theorem band_real {a : ℝ} (ha : a < 1) {x : ℝ} (hx : x ∈ Ioc (-(1/2:ℝ)) (-(1/2)+1)) :
    (x : Circle1) ∈ band a ↔ x ∈ Icc (-(a/2)) (a/2) := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have hy' : y ∈ Ioc (-(1/2:ℝ)) (-(1/2)+1) := by
    constructor <;> linarith [hy.1,hy.2]
  rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy' hx).mp e]

def project (a : ℝ) (f : H) : H :=
  MemLp.toLp _ ((Lp.memLp f).indicator (band_meas a).nullMeasurableSet)

theorem project_ae (a : ℝ) (f : H) : ⇑(project a f) =ᵐ[μ] (band a).indicator f :=
  MemLp.coeFn_toLp _

def cut (a : ℝ) : H →ₗ[ℂ] H where
  toFun := project a
  map_add' f g := by
    apply Lp.ext
    filter_upwards [project_ae a (f+g),Lp.coeFn_add f g,project_ae a f,project_ae a g,
      Lp.coeFn_add (project a f) (project a g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h3,h4]
    by_cases hx : x ∈ band a
    · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,h2,Pi.add_apply]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,indicator_of_notMem hx,add_zero]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [project_ae a (c • f),Lp.coeFn_smul c f,project_ae a f,
      Lp.coeFn_smul c (project a f)] with x h1 h2 h3 h4
    by_cases hx : x ∈ band a <;> simp [h1,h4,h3,Set.indicator,hx,h2]

theorem project_norm (a : ℝ) (f : H) : ‖project a f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [project_ae a f] with x hx
  by_cases h : x ∈ band a <;> simp [hx,Set.indicator,h]

def projection (a : ℝ) : H →L[ℂ] H :=
  (cut a).mkContinuous 1 (fun f => by rw [one_mul];exact project_norm a f)

theorem idempotent (a : ℝ) (f : H) : projection a (projection a f) = projection a f := by
  change project a (project a f) = project a f
  apply Lp.ext
  filter_upwards [project_ae a (project a f),project_ae a f] with x h1 h2
  by_cases h : x ∈ band a <;> simp [h1,Set.indicator,h,h2]

theorem symmetric (a : ℝ) (f g : H) :
    ⟪projection a f,g⟫_ℂ = ⟪f,projection a g⟫_ℂ := by
  change ⟪project a f,g⟫_ℂ = ⟪f,project a g⟫_ℂ
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [project_ae a f,project_ae a g] with x h1 h2
  by_cases h : x ∈ band a <;> simp [h1,h2,Set.indicator,h]

end Mimics.Spectrum
