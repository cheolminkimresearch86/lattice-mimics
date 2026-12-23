module
public import Mimics.RayVariation
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

def width (N : ℕ) : ℝ := 1/(2*(N:ℝ))

theorem clip_delta (hd : 0 < d) {z : ℝ} (hz : x-z ≠ 0) :
    log (cap d x z) - log |x-z| = spike d (x-z) := by
  rw [spike_value hd hz]
  rcases le_total d |x-z| with h|h
  · rw [cap,max_eq_right h,sub_self,max_eq_left (sub_nonpos.mpr (log_le_log hd h))]
  rw [cap,max_eq_left h,max_eq_right (sub_nonneg.mpr (log_le_log (abs_pos.mpr hz) h))]

theorem clip_integral (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (S : Finset ℤ) (i : ℤ) :
    let Z := adjustment N n K ρ S
    let f := fun z => Z z * log (cap (width N) i z)
    Integrable f ∧ |(∫ z, f z) - potential (radius n K) (field N n K ρ S) i| ≤ 16 := by
  intro Z f
  have hp : 0 < (N:ℝ) := by linarith
  have hd : 0 < width N := by unfold width;positivity
  have hi : Integrable Z := (field_bounds hn hk hm S).1
  obtain ⟨ha,hval⟩ := (field_bounds hn hk hm S).2.2.2.2.1 i (not_tip i n K)
  let g := fun z => Z z * log |(i:ℝ)-z|
  change Integrable g at ha
  change (∫ z, g z) = _ at hval
  obtain ⟨hs,harea⟩ := spike_area hd
  have hmaj := (hs.comp_sub_left (i:ℝ)).const_mul (16*(N:ℝ))
  have he : ∀ᵐ z : ℝ, ‖f z-g z‖ ≤ 16*(N:ℝ)*spike (width N) (i-z) := by
    filter_upwards [volume.ae_ne (i:ℝ)] with z hz
    have hv := sub_ne_zero.mpr hz.symm
    unfold f g
    rw [Real.norm_eq_abs,←mul_sub,clip_delta hd hv,abs_mul,abs_of_nonneg (spike_nn hd hv)]
    exact clipped_spike hN hn hk hm hv
  have hf : AEStronglyMeasurable f volume := by
    have hc : Continuous (fun z => log (cap (width N) i z)) :=
      Continuous.log (by unfold cap;fun_prop) (fun z => (cap_pos hd _ _).ne')
    exact hi.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have he' : Integrable (fun z => f z-g z) := hmaj.mono' (hf.sub ha.aestronglyMeasurable) he
  have hf' : Integrable f := by
    simpa only [show (fun z => f z-g z) = f-g from rfl,sub_add_cancel] using he'.add ha
  refine ⟨hf',?_⟩
  rw [←hval,←integral_sub hf' ha,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae he'.norm hmaj he).trans
  rw [integral_const_mul,integral_sub_left_eq_self,harea,width]
  exact le_of_eq (by field_simp)

theorem pair_integral (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (S : Finset ℤ) (j i : ℤ) :
    let F := fun z => adjustment N n K ρ S z * test (width N) j i z
    let V := potential (radius n K) (field N n K ρ S)
    Integrable F ∧ (∫ z, F z) ≤ V j - V i + 32 := by
  intro F V
  obtain ⟨hj,h1⟩ := clip_integral hN hn hk hm S j
  obtain ⟨hi,h2⟩ := clip_integral hN hn hk hm S i
  unfold F test V
  simp_rw [mul_sub]
  refine ⟨hj.sub hi,?_⟩
  rw [integral_sub hj hi]
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

theorem mirror (x y d a : ℝ) : (∫ t in -a..x+y+a, test d x y t) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=-a) (b:=x+y+a) (test d x y) (x+y)
  have he : (fun t => test d x y (x+y-t)) = fun t => -test d x y t := by
    ext t
    unfold test cap
    rw [show x-(x+y-t)=-(y-t) by ring,show y-(x+y-t)=-(x-t) by ring,abs_neg,abs_neg]
    ring
  rw [he,intervalIntegral.integral_neg,show x+y-(x+y+a) = -a by ring,sub_neg_eq_add] at h
  linarith

theorem far_test (hd : 0 < d) (hw : 0 < w) (_hx : x+w ≤ a) (hy : y+w ≤ a) :
    test d x y a ≤ |x-y|/w := by
  unfold test
  rw [←log_div (cap_pos hd _ _).ne' (cap_pos hd _ _).ne']
  apply (log_le_sub_one_of_pos (div_pos (cap_pos hd _ _) (cap_pos hd _ _))).trans
  rw [div_sub_one (cap_pos hd _ _).ne']
  have H : cap d x a - cap d y a ≤ |x-y| := by
    apply sub_le_iff_le_add.mpr
    refine max_le (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left _ _)) ?_
    exact (abs_sub_le x y a).trans (add_le_add le_rfl (le_max_right _ _))
  apply (div_le_div_of_nonneg_right H (cap_pos hd _ _).le).trans
  exact div_le_div_of_nonneg_left (abs_nonneg _) hw
    (le_max_of_le_right (by linarith [neg_le_abs (y-a)]))

theorem far_strip (hd : 0 < d) (hw : 0 < w)
    (hx : x+w ≤ a) (hy : y+w ≤ a) (hx' : x+w ≤ b) (hy' : y+w ≤ b) :
    ‖∫ t in a..b, test d x y t‖ ≤ |x-y|/w * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hx'' := (le_min hx hx').trans ht.1.le
  have hy'' := (le_min hy hy').trans ht.1.le
  rw [Real.norm_eq_abs,abs_le]
  have h := far_test hd hw hy'' hx''
  rw [abs_sub_comm y x] at h
  exact ⟨by unfold test at *;linarith,far_test hd hw hx'' hy''⟩
end Mimics.Rays
