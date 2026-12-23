module
public import Mimics.RaySequence
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

def liftLog (x w t : ℝ) := log (1+(w/cap 1 x t)^2)/2
def kernel (x t s : ℝ) := s/((cap 1 x t)^2+s^2)

theorem kernel_cont (x : ℝ) : Continuous (Function.uncurry (kernel x)) := by
  have h (p : ℝ × ℝ) : 0 < (cap 1 x p.1)^2+p.2^2 := by
    have := cap_pos one_pos x p.1
    positivity
  exact Continuous.div continuous_snd (by unfold cap;fun_prop) (fun p => (h p).ne')

theorem lift_eq (x w t : ℝ) : liftLog x w t = ∫ s in (0:ℝ)..w, kernel x t s := by
  have hp := cap_pos one_pos x t
  have hd (s : ℝ) : HasDerivAt (fun r => liftLog x r t) (kernel x t s) s := by
    have hh := ((((hasDerivAt_id' s).div_const (cap 1 x t)).pow 2).const_add 1).log
      (by dsimp;positivity)
    convert hh.div_const 2 using 1
    · rfl
    unfold kernel
    dsimp
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (kernel x t) from (kernel_cont x).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
  simp [liftLog]

theorem kernel_area (hab : a ≤ b) (hs : 0 < w) (x : ℝ) :
    (∫ t in a..b, kernel x t w) ≤ π := by
  let F (t : ℝ) := arctan ((t-x)/w)
  let D (t : ℝ) := w/((x-t)^2+w^2)
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have ht := (((hasDerivAt_id' t).sub_const x).div_const w)
    convert (hasDerivAt_arctan _).comp t ht using 1
    · rfl
    unfold D
    field_simp
    ring
  have hD : Continuous D := by
    unfold D
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    positivity
  have hk : Continuous (fun t => kernel x t w) :=
    (kernel_cont x).comp (continuous_id.prodMk continuous_const)
  apply (intervalIntegral.integral_mono_on hab (hk.intervalIntegrable _ _)
    (hD.intervalIntegrable _ _) ?_).trans
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hD.intervalIntegrable _ _)]
    unfold F
    linarith [arctan_lt_pi_div_two ((b-x)/w),neg_pi_div_two_lt_arctan ((a-x)/w)]
  intro t _
  apply div_le_div_of_nonneg_left hs.le (by positivity)
  apply add_le_add _ le_rfl
  rw [←sq_abs (x-t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

theorem lift_area (hab : a ≤ b) (hw : 0 ≤ w) (x : ℝ) :
    (∫ t in a..b, liftLog x w t) ≤ π*w := by
  have hi : Integrable (Function.uncurry (kernel x))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 w))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (kernel_cont x).continuousOn).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [lift_eq, intervalIntegral.integral_of_le hw]
  rw [intervalIntegral.integral_of_le hab,integral_integral_swap hi]
  have he : (∫ _ : ℝ in Set.Ioc 0 w, π) = π*w := by
    rw [←intervalIntegral.integral_of_le hw,intervalIntegral.integral_const,smul_eq_mul];ring
  rw [←he]
  apply setIntegral_mono_on hi.integral_prod_right (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
  intro s hs
  rw [←intervalIntegral.integral_of_le hab]
  exact kernel_area hab hs.1 x

theorem lift_cont (x w : ℝ) : Continuous (liftLog x w) := by
  have hc : Continuous (fun t => w/cap 1 x t) :=
    continuous_const.div (by unfold cap;fun_prop) (fun t => (cap_pos one_pos _ _).ne')
  unfold liftLog
  exact (Continuous.log (continuous_const.add (hc.pow 2)) (fun t => by dsimp;positivity)).div_const _

theorem lift_range (x w t : ℝ) :
    0 ≤ liftLog x w t ∧ liftLog x w t ≤ log (1+|w|) := by
  have he : |w/cap 1 x t| ≤ |w| := by
    rw [abs_div,abs_of_pos (cap_pos one_pos x t)]
    exact div_le_self (abs_nonneg _) (le_max_left _ _)
  unfold liftLog
  constructor
  · exact div_nonneg (log_nonneg (by nlinarith)) (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,←log_pow]
  apply log_le_log (by positivity)
  nlinarith [abs_nonneg w, sq_abs (w/cap 1 x t),sq_abs w, abs_nonneg (w/cap 1 x t)]

theorem lift_anti (x w r t : ℝ) (h : |x-r| ≤ |x-t|) : liftLog x w t ≤ liftLog x w r := by
  unfold liftLog
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply log_le_log (by positivity)
  rw [div_pow,div_pow]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos
    (cap_pos one_pos _ _)) (pow_le_pow_left₀ (cap_pos one_pos _ _).le (max_le_max le_rfl h) _))

theorem lift_var (hab : a ≤ b) (x w : ℝ) :
    Variation a b (liftLog x w) (2*log (1+|w|)) := by
  have h1 : Variation (min a x) x (liftLog x w) (log (1+|w|)) := by
    refine ⟨liftLog x w,?_,sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg
      (lift_range x w x).2 (lift_range x w (min a x)).1)⟩
    intro r t _ h ht
    apply le_of_eq
    apply abs_of_nonneg
    exact sub_nonneg.mpr (lift_anti x w t r (by rw [abs_of_nonneg (by linarith : 0 ≤ x-t), abs_of_nonneg (by linarith : 0 ≤ x-r)];linarith))
  have h2 : Variation x (max x b) (liftLog x w) (log (1+|w|)) := by
    refine ⟨fun t => -liftLog x w t,?_,by linarith [(lift_range x w x).2,(lift_range x w (max x b)).1]⟩
    intro r t hr h _
    have ht := lift_anti x w r t (by rw [abs_of_nonpos (by linarith : x-r ≤ 0), abs_of_nonpos (by linarith : x-t ≤ 0)];linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith
  rw [two_mul]
  exact (Variation.glue (min_le_right _ _) (le_max_left _ _) h1 h2).slice
    (min_le_left _ _) hab (le_max_right _ _)
end Mimics.Rays
