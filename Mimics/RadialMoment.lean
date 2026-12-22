module

public import Mimics.UniformMoment

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {X : Measure Config} [IsProbabilityMeasure X] {r : ℕ} {B : ℝ}

def cost (F : SchwartzMap (Coordinates r) ℂ) : ℝ :=
  2^(2*r+2) * (SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ (2*r+2) 0 F)

theorem cost_nn (F : SchwartzMap (Coordinates r) ℂ) : 0 ≤ cost F := by
  unfold cost
  positivity

theorem cost_bound (F : SchwartzMap (Coordinates r) ℂ) (x : Coordinates r) :
    (1+‖x‖)^2 * ‖F x‖ ≤ cost F * radial x := by
  have h := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := 2*r+2)
    (norm_nonneg x) (norm_nonneg (F x)) (F.norm_le_seminorm ℝ x)
    (by simpa using F.norm_pow_mul_le_seminorm ℝ (2*r+2) x :
      ‖x‖^(0 + (2*r+2))*‖F x‖ ≤ SchwartzMap.seminorm ℝ (2*r+2) 0 F)
  simp only [pow_zero,one_mul] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_natCast (1+‖x‖) 2,← Real.rpow_add (by positivity),
    show (↑(2 : ℕ) : ℝ) + -↑(2*r+2 : ℕ) = -↑(2*r : ℕ) by push_cast;ring]
  rfl

theorem load_finite (hB : 0 < B) (hr : 0 < r) (h : AtOrder B X r) (t : ℝ) :
    ∀ᵐ C ∂X, weightSum (move t C) ≠ ∞ := by
  let _ := move_prob X t
  have h1 := weightSum_moment hB hr (order_move h t)
  filter_upwards [ae_of_ae_map (move t).measurable.aemeasurable
    (ae_lt_top (measurable_weightSum.pow_const r) h1.ne)] with C hC
  intro he
  change weightSum (move t C)^r < ∞ at hC
  rw [he,ENNReal.top_pow hr.ne'] at hC
  exact lt_irrefl _ hC

theorem radial_mass (C : Config) (h : weightSum C ≠ ∞) (r : ℕ) :
    Summable (fun l : Fin r ↪ C.Label => radial (fun i => (l i).1)) ∧
    ∑' l : Fin r ↪ C.Label, radial (fun i => (l i).1) ≤ (weightSum C ^ r).toReal := by
  let R : Coordinates r → ℂ := fun x => radial x
  have hn (x) : ‖R x‖ = radial x := by
    rw [show R x = _ from rfl,Complex.norm_real,Real.norm_of_nonneg (radial_nn x)]
  have hu : absoluteMass C R ≤ weightSum C ^ r := by
    simpa using absoluteMass_bound (F := R) zero_le_one
      (fun x => by rw [hn,one_mul];exact radial_product _) C
  have hf := ENNReal.pow_ne_top (n := r) h
  have hs := ENNReal.summable_toReal (ne_top_of_le_ne_top hf hu)
  have hs' : Summable (fun l : Fin r ↪ C.Label => ‖R (fun i => (l i).1)‖) := by
    simpa only [toReal_eNorm] using hs
  rw [absoluteMass_eq hs'.of_norm] at hu
  have ht := ENNReal.toReal_mono hf hu
  rw [ENNReal.toReal_ofReal (show 0 ≤ absoluteSum C R from tsum_nonneg fun _ => norm_nonneg _)] at ht
  simpa only [absoluteSum,hn] using And.intro hs' ht

def env {C : Config} (t : ℝ) (l : Fin r ↪ C.Label) :=
  radial (fun i => (l i).1 + t)

theorem env_sum (C : Config) (t : ℝ) (h : weightSum (move t C) ≠ ∞) (r : ℕ) :
    Summable (fun l : Fin r ↪ C.Label => env t l) ∧
    ∑' l : Fin r ↪ C.Label, env t l ≤ loadAt r t C := by
  let e := (Equiv.refl (Fin r)).embeddingCongr (moveLabels t C)
  let f (l : Fin r ↪ (move t C).Label) := radial (fun i => (l i).1)
  have hu := radial_mass _ h r
  exact ⟨(e.summable_iff (f := f)).mpr hu.1, (e.tsum_eq f).trans_le hu.2⟩

end Mimics.Alignment
