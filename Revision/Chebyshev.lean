module
public import Mimics.LensWidth
public import Mathlib.Analysis.SpecialFunctions.Arsinh
@[expose] public section
noncomputable section
open Real Filter Topology
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1200000

theorem cos_pair (m : ℕ) (u : ℝ) :
    cheb m (cos u) = cos (m*u) ∧ sin u * auxC m (cos u) = sin (m*u) := by
  induction m with
  | zero => simp [cheb,auxC,pell]
  | succ m ih =>
    rw [cheb_step,aux_step,Nat.cast_succ,add_mul,one_mul,cos_add,sin_add,ih.1,← ih.2,
      show cos u^2-1 = -(sin u)^2 by linarith [sin_sq_add_cos_sq u]]
    constructor <;> ring

theorem cosh_pair (m : ℕ) (u : ℝ) :
    cheb m (cosh u) = cosh (m*u) ∧ sinh u * auxC m (cosh u) = sinh (m*u) := by
  induction m with
  | zero => simp [cheb,auxC,pell]
  | succ m ih =>
    rw [cheb_step,aux_step,Nat.cast_succ,add_mul,one_mul,cosh_add,sinh_add,ih.1,← ih.2,
      show cosh u^2-1 = (sinh u)^2 by linarith [cosh_sq u]]
    constructor <;> ring

theorem outside_formula (m : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    cheb m y = cosh (m*(2*arsinh (√((y-1)/2)))) := by
  have he : cosh (2*arsinh (√((y-1)/2))) = y := by
    rw [cosh_two_mul,cosh_sq,sinh_arsinh,sq_sqrt (by linarith)]
    ring
  exact (congrArg (cheb m) he.symm).trans (cosh_pair _ _).1

theorem both_branches (m : ℕ) {y : ℝ} (hy : -1 ≤ y) :
    cheb m y = cos (m*(2*arcsin (√((1-y)/2)))) +
        cosh (m*(2*arsinh (√((y-1)/2)))) - 1 := by
  rcases le_total 1 y with h|h
  · rw [outside_formula m h,sqrt_eq_zero_of_nonpos (by linarith : (1-y)/2 ≤ 0)]
    simp
  have hi : √((1-y)/2) ≤ 1 := by
    nlinarith [sq_sqrt (by linarith : 0 ≤ (1-y)/2)]
  have he : cos (2*arcsin (√((1-y)/2))) = y := by
    rw [cos_two_mul']
    have ht := sin_sq_add_cos_sq (arcsin (√((1-y)/2)))
    rw [sin_arcsin (by linarith [sqrt_nonneg ((1-y)/2)]) hi,sq_sqrt (by linarith)] at ht ⊢
    linarith
  rw [sqrt_eq_zero_of_nonpos (by linarith : (y-1)/2 ≤ 0)]
  simpa using (congrArg (cheb m) he.symm).trans (cos_pair _ _).1

theorem parity (m : ℕ) (x : ℝ) : cheb m (-x) = (-1:ℝ)^m*cheb m x ∧
    auxC m (-x) = -((-1:ℝ)^m)*auxC m x := by
  induction m with
  | zero => simp [cheb,auxC,pell]
  | succ m ih =>
    rw [cheb_step,cheb_step,aux_step,aux_step,ih.1,ih.2,pow_succ]
    constructor <;> ring

theorem envelope (m : ℕ) {y b : ℝ} (hb : 1 ≤ b) (hy : |y| ≤ b) :
    |cheb m y| ≤ cheb m b := by
  rw [outside_formula m hb]
  rcases le_total |y| 1 with h | h
  · exact (cheb_unit m h).trans (one_le_cosh _)
  have he : |cheb m y| = |cheb m (|y|)| := by
    rcases le_total 0 y with hp|hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp,parity m y |>.1,abs_mul,abs_pow];simp
  rw [he,outside_formula m h,abs_of_pos (cosh_pos _),cosh_le_cosh,abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr (sqrt_nonneg _))))]
  apply le_trans _ (le_abs_self _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (arsinh_le_arsinh.mpr (sqrt_le_sqrt (by linarith))) (by norm_num)) (by positivity)

theorem linear_scale {f : ℝ → ℝ} (h : HasDerivAt f 1 0) (h0 : f 0 = 0)
    {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hx : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)*f (u n)) atTop (𝓝 x) := by
  have hd : ContinuousAt (dslope f 0) 0 := continuousAt_dslope_same.mpr h.differentiableAt
  have hs := hx.mul (hd.tendsto.comp hu)
  rw [dslope_same,h.deriv,mul_one] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  have := sub_smul_dslope f 0 (u n)
  simp only [h0,sub_zero,smul_eq_mul] at this
  simp only [Function.comp_apply,mul_assoc,this]

theorem cos_defect (x : ℝ) : Tendsto (fun m : ℕ => (m:ℝ)^2*(1-cos (x/m)))
    atTop (𝓝 (x^2/2)) := by
  let u (m : ℕ) := (x/2)/m
  have hu : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun m : ℕ => (m:ℝ)*u m) atTop (𝓝 (x/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold u;field_simp
  have hs := linear_scale (by simpa using hasDerivAt_sin 0) sin_zero hu hx
  have ht := (hs.pow 2).const_mul 2
  rw [show 2*(x/2)^2 = x^2/2 by ring] at ht
  apply ht.congr'
  filter_upwards with m
  rw [show x/(m:ℝ) = 2*u m by unfold u;ring,cos_two_mul']
  nlinarith only [congrArg (fun t => (m:ℝ)^2*t) (sin_sq_add_cos_sq (u m))]

def argument (R γ : ℝ) (m : ℕ) (x : ℝ) := cos (γ*x/m)/cos (γ*R/m)
def approx (R γ : ℝ) (m : ℕ) (x : ℝ) := cheb m (argument R γ m x)
def limit (R γ x : ℝ) :=
  cos (√((γ*x)^2-(γ*R)^2)) + cosh (√((γ*R)^2-(γ*x)^2)) - 1

theorem cos_large (x : ℝ) : Tendsto (fun m : ℕ => cos (x/m)) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => x/m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp ht
theorem scaled_argument (R γ x : ℝ) : Tendsto
    (fun m : ℕ => (m:ℝ)^2 * (argument R γ m x - 1))
    atTop (𝓝 (((γ*R)^2-(γ*x)^2)/2)) := by
  have h := ((cos_defect (γ*R)).sub (cos_defect (γ*x))).div (cos_large (γ*R)) one_ne_zero
  rw [div_one,←sub_div] at h
  apply h.congr'
  filter_upwards [(cos_large (γ*R)).eventually (lt_mem_nhds zero_lt_one)] with m hm
  simp only [Pi.div_apply,argument];field_simp;ring

end Mimics.Pattern.FixedRadius
