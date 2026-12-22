module

public import Mimics.Frequency

@[expose] public section
/-! Paper I §2.3. A direct quadrature formula for the determinant density.
The mask is never widened to a closed test box at the alias boundary. -/
noncomputable section
open MeasureTheory Work2.Model
namespace Mimics.Sampling

variable {r : ℕ} {a B : ℝ} {F : SchwartzMap (Coordinates r) ℂ}

def scaled (a : ℝ) (F : SchwartzMap (Coordinates r) ℂ) (x : Coordinates r) :=
  F (a • x) * (sineDensity (a • x) : ℂ)

def sign (σ : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem expansion (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) (x : Coordinates r) :
    scaled a F x = ∑ σ : Equiv.Perm (Fin r), sign σ *
      part a σ Finset.univ (dilated F a ha) x := by
  have he : sineDensity (a • x) =
      (Matrix.of fun i j => Work2.sineKernel ((a • x) i - (a • x) j)).det := rfl
  rw [scaled, he]
  rw [Matrix.det_apply', Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [sign, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod, part,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_sub, dilated_apply]
  ring

theorem scaled_cont (a : ℝ) (F : SchwartzMap (Coordinates r) ℂ) : Continuous (scaled a F) :=
  (F.continuous.comp ((continuous_const (y := a)).smul continuous_id)).mul
    (Complex.continuous_ofReal.comp ((continuous_density _).comp
      ((continuous_const (y := a)).smul continuous_id)))

theorem scaled_int (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) :
    Integrable (scaled a F) :=
  (dilated F a ha).integrable.norm.mono' (scaled_cont a F).aestronglyMeasurable
    (ae_of_all _ fun x => reference_norm F (a • x))

theorem no_alias (ha : 0 < a) (hw : a * (1 + B) ≤ 1) (hF : Box B F)
    (k : Sites r) (hk : k ≠ 0) : fourier (scaled a F) (vec k) = 0 := by
  let G := dilated F a ha
  let f := fun (σ : Equiv.Perm (Fin r)) x =>
    sign σ * (part a σ Finset.univ G x * osc x (vec k))
  have hi (σ : Equiv.Perm (Fin r)) : Integrable (f σ) := by
    obtain ⟨hc,ht⟩ := part_regular a σ Finset.univ G.continuous G.integrable
    apply Integrable.const_mul
    apply ht.norm.mono'
    · exact (hc.mul (show Continuous (fun x => osc x (vec k)) by unfold osc; fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun x => by simp [osc_norm]
  have he (x : Coordinates r) : scaled a F x * osc x (vec k) = ∑ σ, f σ x := by
    rw [expansion ha F, Finset.sum_mul]
    simp only [f, G, mul_assoc]
  change (∫ x, scaled a F x * osc x (vec k)) = 0
  simp only [he]
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  apply Finset.sum_eq_zero
  intro σ _
  unfold f
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (permutation_vanish hF ha hw σ k hk)

theorem integral_scaled (ha : 0 < a) (F : SchwartzMap (Coordinates r) ℂ) :
    (∫ x, scaled a F x) =
      (a^r)⁻¹ • (∫ y, F y * (sineDensity y : ℂ)) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Coordinates r))
    (fun y => F y * (sineDensity y : ℂ)) a (hR := ha.le)
  rw [Module.finrank_fin_fun] at h
  exact h

def loc (a θ : ℝ) (j : Sites r) : Coordinates r := fun i => site a θ (j i)

theorem loc_eq (a θ : ℝ) (j : Sites r) :
    loc a θ j = a • ((fun _ => θ) + vec j : Coordinates r) := by
  ext i
  simp [loc, site, vec, add_comm]

theorem summable_grid (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ) :
    Summable (fun j : Sites r => F (loc a θ j)) := by
  simp only [loc_eq]
  exact series_bound (f := dilated F a ha) (decayCost_nn _) (radial_bound _) (fun _ => θ)

theorem quadrature (ha : 0 < a) (hw : a * (1 + B) ≤ 1) (hF : Box B F) (θ : ℝ) :
    HasSum (fun j : Sites r => (a^r : ℝ) • (F (loc a θ j) * (sineDensity (loc a θ j) : ℂ)))
      (∫ y, F y * (sineDensity y : ℂ)) := by
  have hb (x : Coordinates r) : ‖scaled a F x‖ ≤ decayCost (dilated F a ha) * radial x :=
    (reference_norm F _).trans (radial_bound (dilated F a ha) x)
  have h := (poisson (scaled_cont a F) (scaled_int ha F) (decayCost_nn _) hb
    (no_alias ha hw hF) (fun _ => θ)).const_smul (a^r : ℝ)
  rw [integral_scaled ha, smul_inv_smul₀ (pow_ne_zero _ ha.ne')] at h
  simp only [loc_eq]
  exact h

end Mimics.Sampling
