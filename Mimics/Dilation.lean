module

public import Mimics.Spec21
public import Mimics.Decay

@[expose] public section
/-! W17 Dilate on the whole coordinate product, with the exact Jacobian.
The bound is coordinatewise, with no trace restriction. -/
noncomputable section
open Work2.Model MeasureTheory Set Filter Topology
namespace Mimics
variable {r : ℕ} {B : ℝ} {F : SchwartzMap (Coordinates r) ℂ}

def homothety (r : ℕ) (d : ℝ) (hd : 0 < d) : Coordinates r ≃L[ℝ] Coordinates r where
  toFun x := d • x
  invFun x := d⁻¹ • x
  left_inv x := inv_smul_smul₀ hd.ne' x
  right_inv x := smul_inv_smul₀ hd.ne' x
  map_add' := smul_add d
  map_smul' c x := smul_comm d c x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dilated (F : SchwartzMap (Coordinates r) ℂ) (d : ℝ) (hd : 0 < d) :
    SchwartzMap (Coordinates r) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (homothety r d hd) F

@[simp] theorem dilated_apply (F : SchwartzMap (Coordinates r) ℂ) (d : ℝ) (hd : 0 < d)
    (x : Coordinates r) : dilated F d hd x = F (d • x) := rfl

theorem dilated_fourier (F : SchwartzMap (Coordinates r) ℂ) (d : ℝ) (hd : 0 < d)
    (ξ : Coordinates r) :
    fourier (dilated F d hd) ξ = (d^r)⁻¹ • fourier F (d⁻¹ • ξ) := by
  have hi := Measure.integral_comp_smul_of_nonneg (volume : Measure (Coordinates r))
    (fun y => F y * Complex.exp
      (((-2 * Real.pi * ∑ i, y i * (d⁻¹ • ξ) i : ℝ) : ℂ) * Complex.I)) d (hR:=hd.le)
  rw [Module.finrank_fin_fun] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have he : ∑ i, (d • x) i * (d⁻¹ • ξ) i = ∑ i, x i * ξ i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  simp only [he, dilated_apply]

theorem dilated_support (h : ClosedBox B F) {d : ℝ} (hd : 0 < d) :
    ClosedBox (d*B) (dilated F d hd) := by
  intro ξ hξ i
  have hi : d⁻¹ • ξ ∈ tsupport (fourier F) := by
    have he : tsupport (fourier (dilated F d hd)) ⊆
        (fun y => d⁻¹ • y) ⁻¹' tsupport (fourier F) := by
      have hcont : Continuous (fun y : Coordinates r => d⁻¹ • y) := by fun_prop
      refine closure_minimal ?_ ((isClosed_tsupport (fourier F)).preimage hcont)
      intro y hy
      apply subset_tsupport
      intro hz
      exact hy (by rw [dilated_fourier, hz, smul_zero])
    exact he hξ
  have hh := h _ hi i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hd] at hh
  exact (inv_mul_le_iff₀ hd).mp hh

theorem closed_inside {b : ℝ} (h : ClosedBox b F) (hb : b < B) : Box B F := by
  have hs : tsupport (fourier F) ⊆ univ.pi (fun _ => Icc (-b) b) :=
    fun ξ hξ i _ => abs_le.mp (h _ hξ i)
  exact ⟨(isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset (isClosed_tsupport _) hs,
    fun ξ hξ i => (h _ hξ i).trans_lt hb⟩

theorem controlled_dilates (F : SchwartzMap (Coordinates r) ℂ)
    (d : ℕ → ℝ) (hd : ∀ n, 1/2 ≤ d n) (ht : Tendsto d atTop (𝓝 1)) :
    Controlled (fun n => dilated F (d n) (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hd n))) F := by
  constructor
  · intro x
    have hx : Tendsto (fun n => d n • x) atTop (𝓝 x) := by
      simpa using ht.smul (tendsto_const_nhds (x:=x))
    exact (F.continuous.tendsto _).comp hx
  · refine ⟨decayCost F * 2^(2*r), mul_nonneg (decayCost_nn _) (by positivity),?_⟩
    intro n x
    rw [dilated_apply,mul_assoc]
    exact (radial_bound F _).trans (mul_le_mul_of_nonneg_left (radial_smul x (hd n)) (decayCost_nn F))

end Mimics
