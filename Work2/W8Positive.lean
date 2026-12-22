module

public import Work2.PairQuadrature
public import Work2.Occurrences
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Finite ordinary Fourier squares and limits in equation (positivepairing).
The two indices in each finite square are independent occurrence labels. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate
namespace Work2.W8

def inverseWeight (b : ℝ → ℝ) (u : ℝ) : ℂ := ∫ ξ, (b ξ:ℂ) * modulation ξ u

def pairing (μ : Measure ℝ) (b : ℝ → ℝ) : ℝ := (∫ u, inverseWeight b u ∂μ).re

def sinePairing (b : ℝ → ℝ) : ℝ :=
  (inverseWeight b 0 + ∫ u, inverseWeight b u*(1-(sineKernel u:ℂ)^2)).re

theorem inverseWeight_eq_fourierInv (b : ℝ → ℝ) :
    inverseWeight b = 𝓕⁻ (fun x => (b x:ℂ)) := by
  ext u
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  unfold inverseWeight
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul,mul_comm]
  congr 1
  unfold modulation
  congr 2
  push_cast
  ring

theorem integrable_wave {b : ℝ → ℝ} (hb : Integrable b) (u : ℝ) :
    Integrable (fun ξ => (b ξ:ℂ)*modulation ξ u) := by
  apply hb.norm.mono' (hb.ofReal.aestronglyMeasurable.mul
    (show Continuous (fun ξ => modulation ξ u) by unfold modulation; fun_prop).aestronglyMeasurable)
  exact ae_of_all _ (fun ξ => by simp)

theorem continuous_inverseWeight {b : ℝ → ℝ} (hb : Integrable b) : Continuous (inverseWeight b) := by
  apply continuous_of_dominated (bound:=fun ξ => ‖b ξ‖)
  · intro u; exact (integrable_wave hb u).aestronglyMeasurable
  · intro u; exact ae_of_all _ (fun ξ => by simp)
  · exact hb.norm
  · apply ae_of_all
    intro ξ
    unfold modulation
    fun_prop

theorem norm_inverseWeight_le {b : ℝ → ℝ} (u : ℝ) :
    ‖inverseWeight b u‖ ≤ ∫ ξ, ‖b ξ‖ := by
  simpa only [inverseWeight,norm_mul,norm_modulation,mul_one,Complex.norm_real]
    using norm_integral_le_integral_norm (fun ξ => (b ξ:ℂ)*modulation ξ u)

@[simp] theorem modulation_zero_arg (ξ : ℝ) : modulation ξ 0=1 := by simp [modulation]

theorem inverseWeight_zero (b : ℝ → ℝ) : inverseWeight b 0 = (∫ ξ, b ξ : ℝ) := by
  simp [inverseWeight,integral_complex_ofReal]

theorem inverseWeight_sub {b c : ℝ → ℝ} (hb : Integrable b) (hc : Integrable c) (u : ℝ) :
    inverseWeight (fun ξ => c ξ-b ξ) u = inverseWeight c u-inverseWeight b u := by
  simp only [inverseWeight,Complex.ofReal_sub,sub_mul,integral_sub (integrable_wave hc _) (integrable_wave hb _)]

theorem inverseWeight_reflect {b : ℝ → ℝ} (hb : Integrable b) (u : ℝ) :
    inverseWeight (fun ξ => b (-ξ)) u = inverseWeight b (-u) := by
  unfold inverseWeight
  have h := integral_neg_eq_self (μ:=volume) (fun ξ : ℝ => (b ξ:ℂ)*modulation ξ (-u))
  simpa [modulation] using h

theorem modulation_product (ξ p q : ℝ) :
    conj (modulation ξ p) * modulation ξ q = modulation ξ (q-p) := by
  unfold modulation
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp
  push_cast
  rw [show (starRingEnd ℂ) 2 = 2 by exact map_ofNat _ _]
  ring

/-- A finite Fourier field may have arbitrary real occurrence weights. -/
def field {ι : Type*} (s : Finset ι) (x a : ι → ℝ) (ξ : ℝ) : ℂ :=
  ∑ i ∈ s, (a i : ℂ)*modulation ξ (x i)

theorem field_sq {ι : Type*} (s : Finset ι) (x a : ι → ℝ) (ξ : ℝ) :
    ((‖field s x a ξ‖^2 : ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (a i:ℂ)*a j*modulation ξ (x j-x i) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  unfold field
  rw [map_sum]
  simp only [map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [←modulation_product]
  ring

theorem finite_square {ι : Type*} (s : Finset ι) (x a : ι → ℝ)
    {b : ℝ → ℝ} (hb : Integrable b) :
    ((∫ ξ, b ξ*‖field s x a ξ‖^2 : ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (a i:ℂ)*a j*inverseWeight b (x j-x i) := by
  have he (ξ : ℝ) : ((b ξ*‖field s x a ξ‖^2 : ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((a i:ℂ)*a j)*((b ξ:ℂ)*modulation ξ (x j-x i)) := by
    rw [Complex.ofReal_mul,field_sq]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have ht (i j : ι) : Integrable (fun ξ : ℝ => ((a i:ℂ)*a j)*((b ξ:ℂ)*modulation ξ (x j-x i))) :=
    (integrable_wave hb _).const_mul _
  rw [←integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  simp only [integral_const_mul,inverseWeight]

theorem finite_square_nonnegative {ι : Type*} (s : Finset ι) (x a : ι → ℝ)
    {b : ℝ → ℝ} (hb : Integrable b) (hpos : 0 ≤ b) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, (a i:ℂ)*a j*inverseWeight b (x j-x i)).re := by
  rw [←finite_square s x a hb,Complex.ofReal_re]
  exact integral_nonneg (fun ξ => mul_nonneg (hpos ξ) (sq_nonneg _))

def overlap (B u : ℝ) : ℝ := max (B-|u|) 0

def tent (B u : ℝ) : ℝ := max (1-|u|/B) 0

theorem overlap_volume (B u : ℝ) :
    volume.real (Ico (0:ℝ) B ∩ Ico (-u) (B-u)) = overlap B u := by
  rw [Ico_inter_Ico, Real.volume_real_Ico]
  unfold overlap
  simp only [abs_eq_max_neg,max_def,min_def]
  split_ifs <;> linarith

theorem overlap_eq_tent {B : ℝ} (hB : 0<B) (u : ℝ) : overlap B u = B*tent B u := by
  unfold overlap tent
  rw [mul_max_of_nonneg _ _ hB.le,mul_sub,mul_one,mul_zero]
  congr 2
  field_simp

theorem tent_le_one {B : ℝ} (hB : 0≤B) (u : ℝ) : tent B u ≤ 1 :=
  max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hB)) zero_le_one

theorem tendsto_tent (u : ℝ) : Tendsto (fun B : ℝ => tent B u) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun B : ℝ => |u|/B) atTop (𝓝 0))
  simpa [tent] using (h.max (tendsto_const_nhds (x:=(0:ℝ))))

/-- Dominated convergence on the raw reduced measure; absolute integrability of
the inverse transform is the only tail input used by this step. -/
theorem tent_limit (μ : Measure ℝ) {b : ℝ → ℝ} (h : Integrable (inverseWeight b) μ) :
    Tendsto (fun n : ℕ => (∫ u, (tent (n+1:ℝ) u:ℂ)*inverseWeight b u ∂μ).re)
      atTop (𝓝 (pairing μ b)) := by
  apply Complex.continuous_re.continuousAt.tendsto.comp
  apply tendsto_integral_of_dominated_convergence (fun u => ‖inverseWeight b u‖)
  · intro n
    exact (show Continuous (fun u : ℝ => (tent (n+1:ℝ) u:ℂ)) by unfold tent; fun_prop).aestronglyMeasurable.mul h.aestronglyMeasurable
  · exact h.norm
  · intro n
    exact ae_of_all _ (fun u => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (tent_le_one (by positivity) _))
  · apply ae_of_all
    intro u
    have ht := (tendsto_tent u).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const (inverseWeight b u)

#print axioms finite_square
#print axioms finite_square_nonnegative
#print axioms tent_limit
end Work2.W8
