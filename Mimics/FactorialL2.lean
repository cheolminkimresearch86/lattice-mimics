module

public import Mimics.RadialMoment

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {X : Measure Config} [IsProbabilityMeasure X] {r : ℕ} {B : ℝ}

def stat (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) (C : Config) :=
  C.factorialSum (translated F (fun _ => t))

def refMean (F : SchwartzMap (Coordinates r) ℂ) :=
  ∫ x, F x * (sineDensity x:ℂ)

def centered (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) (C : Config) :=
  stat F t C - refMean F

omit [IsProbabilityMeasure X] in
theorem stat_mean (h : AtOrder B X r) {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t : ℝ) :
    (∫ C, stat F t C ∂X) = refMean F :=
  (h _ (translated_box hf (fun _ => t))).2.2.trans (reference_translate F t)

theorem radial_plain (F : SchwartzMap (Coordinates r) ℂ) (x : Coordinates r) :
    ‖F x‖ ≤ cost F * radial x :=
  le_trans (le_mul_of_one_le_left (norm_nonneg _)
    (show 1 ≤ (1+‖x‖)^2 from one_le_pow₀ (by simp))) (cost_bound _ _)

theorem stat_abs (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) (C : Config)
    (h : weightSum (move t C) ≠ ∞) :
    ‖stat F t C‖ ≤ cost F * loadAt r t C := by
  have hd := env_sum C t h r
  let f (l : Fin r ↪ C.Label) := F (fun i => (l i).1 + t)
  have hc (l : Fin r ↪ C.Label) : ‖f l‖ ≤ cost F * env t l := radial_plain _ _
  have hs := hd.1.mul_left (cost F)
  change ‖∑' l, f l‖ ≤ _
  calc
    _ ≤ ∑' l, ‖f l‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) hc hs)
    _ ≤ ∑' l : Fin r ↪ C.Label,cost F * env t l := (Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) hc hs).tsum_le_tsum hc hs
    _ ≤ _ := by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hd.2 (cost_nn F)

theorem stat_L2 (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    (h2 : AtOrder B X (r+r)) (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) :
    MemLp (stat F t) 2 X := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  refine ((square_moment hr h2 g t).1.const_mul (cost F)).of_le
    (factorial_integrable hB hr h (translated F (fun _ => t))).aestronglyMeasurable ?_
  filter_upwards [load_finite hB hr h t] with C hc
  exact (stat_abs F t C hc).trans (le_abs_self _)

theorem centered_L2 (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    (h2 : AtOrder B X (r+r)) (F : SchwartzMap (Coordinates r) ℂ) (t : ℝ) :
    MemLp (centered F t) 2 X :=
  (stat_L2 hB hr h h2 F t).sub (memLp_const _)

theorem centered_covar (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r)
    (h2 : AtOrder B X (r+r)) {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t u : ℝ) :
    (∫ C, centered F t C * conj (centered F u C) ∂X) =
    (∫ C, stat F t C * conj (stat F u C) ∂X) - refMean F * conj (refMean F) := by
  have ha := stat_L2 hB hr h h2 F t
  have hb := stat_L2 hB hr h h2 F u
  have hi := ha.integrable (by norm_num)
  have hj : Integrable (fun C => conj (stat F u C)) X :=
    (hb.star.integrable (by norm_num))
  have hm : Integrable (fun C => stat F t C * conj (stat F u C)) X :=
    ha.integrable_mul hb.star
  have he : (∫ C, conj (stat F u C) ∂X) = conj (refMean F) := by
    rw [integral_conj,stat_mean h hf]
  unfold centered
  simp_rw [map_sub,sub_mul,mul_sub]
  have h1 : Integrable (fun C => stat F t C * conj (stat F u C) -
      stat F t C * conj (refMean F)) X := hm.sub (hi.mul_const _)
  have h3 : Integrable (fun C => refMean F * conj (stat F u C) -
      refMean F * conj (refMean F)) X := (hj.const_mul _).sub (integrable_const _)
  rw [integral_sub h1 h3,
    integral_sub hm (hi.mul_const _),integral_sub (hj.const_mul _) (integrable_const _),
    integral_const_mul,integral_mul_const,integral_const,stat_mean h hf,he]
  simp

end Mimics.Alignment
