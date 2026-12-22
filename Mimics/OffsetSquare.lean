module

public import Mimics.OffsetAverage

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

theorem lift_square (ν : Measure ℝ) [IsProbabilityMeasure ν] (hf : Regular f) (s : ℝ) :
    Integrable (fun p : ℝ × ℝ => (f (p.1+s*p.2))^2) (volume.prod ν) := by
  have hc := hf.cont
  apply (integrable_prod_iff' (by fun_prop)).mpr
  constructor
  · exact ae_of_all _ fun y =>
      (measurePreserving_add_right volume (s*y)).integrable_comp_of_integrable hf.sq
  · have he (y : ℝ) : (∫ x : ℝ, ‖f (x+s*y)^2‖) = ∫ x, ‖f x ^2‖ :=
      integral_add_right_eq_self (fun x => ‖f x ^ 2‖) _
    simp_rw [he]
    exact integrable_const _

theorem moment_sq (hν : OnUnit ν) (hf : Regular f) (s : ℝ) (k : ℕ) (x : ℝ) :
    moment ν s k f x ^ 2 ≤ ∫ y, (f (x+s*y))^2 ∂ν := by
  let a := moment ν s k f x
  let w := fun y => y^k * f (x+s*y)
  have hc := hf.cont
  have hw : Integrable w ν := unit_int hν (by unfold w;fun_prop)
  have ht : Integrable (fun y => f (x+s*y)^2) ν := unit_int hν (by fun_prop)
  have hle : ∀ᵐ y ∂ν, 2*a*w y ≤ a^2 + f (x+s*y)^2 := by
    filter_upwards [hν] with y hy
    have hu : |w y| ≤ |f (x+s*y)| := by
      dsimp only [w]
      rw [← Real.norm_eq_abs,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (unit_pow hy k)
    have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,sq_abs] at hv
    nlinarith [sq_nonneg (a-w y)]
  have h := integral_mono_ae (hw.const_mul (2*a)) ((integrable_const (a^2)).add ht) hle
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (integrable_const _) ht,integral_const,
    probReal_univ,one_smul,show (∫ y,w y ∂ν) = a by rfl] at h
  change a^2 ≤ _
  linarith

theorem moment_regular (hν : OnUnit ν) (hf : Regular f) (s : ℝ) (k : ℕ) :
    Regular (moment ν s k f) := by
  obtain ⟨hc,hb⟩ := moment_reg hν hf s k
  refine ⟨hc,?_,hb⟩
  apply ((lift_square ν hf s).integral_prod_left).mono' (hc.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact moment_sq hν hf s k x

theorem lift_L2 (ν : Measure ℝ) [IsProbabilityMeasure ν] (hf : Regular f) (s : ℝ) :
    MemLp (fun p : ℝ × ℝ => f (p.1+s*p.2)) 2 (volume.prod ν) :=
  (memLp_two_iff_integrable_sq (by have := hf.cont;fun_prop)).mpr (lift_square ν hf s)

theorem moment_zero (hf : Regular f) (h : (∫ x, f x * f x) = 0) (x : ℝ) :
    f x = 0 := by
  by_contra he
  have hp := integral_pos_of_integrable_nonneg_ne_zero (hf.cont.pow 2) hf.sq
    (fun x => sq_nonneg _) (pow_ne_zero 2 he)
  simp_rw [sq] at hp
  exact hp.ne' h

end Mimics.Alignment
