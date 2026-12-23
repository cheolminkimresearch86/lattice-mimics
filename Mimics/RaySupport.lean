module
public import Mimics.RayContour
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

open scoped FourierTransform
open Complex (I)
variable {F : ℂ → ℂ}

theorem decay_side (hf : Rapid F b) (w : ℝ) (hw : b < 2*π*|w|) :
    (∫ x : ℝ, twist F w (x+0*I)) = 0 := by
  obtain ⟨C,hC,h⟩ := hf.2 2
  have hh (y : ℝ) : ‖∫ x : ℝ, twist F w (x+0*I)‖ ≤ C * strip b w y * π := by
    rw [shift hf.1 hC h w y]
    exact (horizontal hf.1 h w y).2
  let y (n : ℕ) : ℝ := if w < 0 then n else -(n:ℝ)
  have he (n : ℕ) : strip b w (y n) = exp ((b - 2*π*|w|)*n) := by
    unfold y strip
    split
    · rename_i hx
      rw [abs_of_neg hx,abs_of_nonneg (Nat.cast_nonneg _)]
      congr 1;ring
    · rename_i hx
      rw [abs_of_nonneg (not_lt.mp hx),abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      congr 1;ring
  have ht : Tendsto (fun n : ℕ => C * strip b w (y n) * π) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (sub_neg.mpr hw))).const_mul C).mul_const π
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n => hh (y n)))

theorem band_from_rapid (hf : Rapid F b) (hd : b ≤ 2*π*d) :
    Hole.Width d (fun x : ℝ => F x) := by
  obtain ⟨f,he⟩ := rapid_schwartz hf
  refine ⟨f,he,?_⟩
  intro w hw
  have hh := decay_side hf w (hd.trans_lt (mul_lt_mul_of_pos_left hw (by positivity)))
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,←hh]
  apply integral_congr_ae
  filter_upwards with x
  rw [he,twist,zero_mul,add_zero,smul_eq_mul]
  unfold osc freq
  congr 2
  push_cast
  ring

theorem rapid_scale (hf : Rapid F b) (ha : 0 < a) (ha' : a ≤ 1) :
    Rapid (fun z => F (z/(a:ℂ))) (b/a) := by
  refine ⟨hf.1.comp (differentiable_id.div_const _),?_⟩
  intro k
  obtain ⟨C,hC,hh⟩ := hf.2 k
  refine ⟨C,hC,?_⟩
  intro z
  have hs : ‖z‖ ≤ ‖z/(a:ℂ)‖ := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right (norm_nonneg z) ha')
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) hs) k)
      (norm_nonneg (F (z/a)))).trans
  apply (hh _).trans_eq
  rw [Complex.div_ofReal_im,abs_div,abs_of_pos ha]
  ring_nf

def reserve (N : ℕ) (ρ : ℝ) := density N ρ/2 + 1/(4*(N:ℝ))
theorem reserve_lt (hp : (0:ℝ) < N) (ρ : ℝ) : reserve N ρ < (1-ρ)/2 := by
  unfold reserve density
  field_simp
  linarith

theorem rate_le (hp : (0:ℝ) < N) (ρ : ℝ) : rate N ρ ≤ 2*π*reserve N ρ := by
  unfold rate reserve
  field_simp
  linarith [pi_pos]

theorem local_width (hp : (0:ℝ) < N) (h : Good N n K ρ S u v A) :
    Hole.Width (reserve N ρ) (fun x => (localized N n K S u v x:ℂ)) := by
  obtain ⟨F,hr,he⟩ := complex_localized hp h
  rw [←funext he]
  exact band_from_rapid hr (rate_le hp ρ)

theorem actual_band (ha : 0 < a) (ha' : a ≤ 1) (hp : (0:ℝ) < N)
    (h : Good N n K ρ S u v A) :
    Pattern.BandSeq a 0 (((1-ρ)/2)/a) (fun i => localized N n K S u v i) := by
  obtain ⟨F,hr,he⟩ := complex_localized hp h
  have ht : rate N ρ / a ≤ 2*π*(reserve N ρ/a) := by
    rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (rate_le hp ρ) ha.le
  apply Pattern.trace_width (band_from_rapid (rapid_scale hr ha ha') ht) _
    (div_lt_div_of_pos_right (reserve_lt hp ρ) ha)
  intro i
  rw [←Complex.ofReal_div]
  simp only [site,add_zero]
  rw [mul_div_cancel_left₀ _ ha.ne',he]
end Mimics.Rays
