module

public import Mimics.Absolute

@[expose] public section
/-! Two Schwartz seminorms suffice for both sides of the identity.
The radial estimate refines W17 FactorialSummability with an explicit
continuous constant. Its envelope also covers contractions near one. -/
noncomputable section
open Work2.Model MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Mimics
variable {r : ℕ}

def radial (x : Coordinates r) : ℝ := (1+‖x‖)^(-((2*r:ℕ):ℝ))

theorem radial_nn (x : Coordinates r) : 0 ≤ radial x := by unfold radial; positivity

theorem radial_integrable (hr : 0 < r) : Integrable (@radial r) := by
  apply integrable_one_add_norm
  rw [Module.finrank_fin_fun]
  exact_mod_cast (by omega : r < 2*r)

theorem radial_product (x : Coordinates r) :
    radial x ≤ ∏ i, (1+‖x i‖)^(-(2:ℝ)) := by
  unfold radial
  rw [show -((2*r:ℕ):ℝ) = -(2:ℝ)*(r:ℝ) by push_cast; ring,
    Real.rpow_mul (by positivity), Real.rpow_natCast]
  calc
    _ = ∏ _ : Fin r, (1+‖x‖)^(-(2:ℝ)) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_pi_norm x i]) (by norm_num))

def decayCost (F : SchwartzMap (Coordinates r) ℂ) : ℝ :=
  2^(2*r) * (SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ (2*r) 0 F)

theorem decayCost_nn (F : SchwartzMap (Coordinates r) ℂ) : 0 ≤ decayCost F := by
  unfold decayCost; positivity

theorem decayCost_continuous (r : ℕ) : Continuous (@decayCost r) := by
  have hc := (schwartz_withSeminorms ℝ (Coordinates r) ℂ).continuous_seminorm
  exact continuous_const.mul ((hc (0,0)).add (hc (2*r,0)))

theorem radial_bound (F : SchwartzMap (Coordinates r) ℂ) (x : Coordinates r) :
    ‖F x‖ ≤ decayCost F * radial x := by
  have h := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := 2*r)
    (norm_nonneg x) (norm_nonneg (F x)) (F.norm_le_seminorm ℝ x)
    (by simpa using F.norm_pow_mul_le_seminorm ℝ (2*r) x :
      ‖x‖^(0 + 2*r)*‖F x‖ ≤ SchwartzMap.seminorm ℝ (2*r) 0 F)
  simp only [pow_zero,one_mul] at h
  exact h

theorem radial_smul (x : Coordinates r) {d : ℝ} (hd : 1/2 ≤ d) :
    radial (d • x) ≤ 2^(2*r) * radial x := by
  have hp : 0 ≤ d := by linarith
  unfold radial
  rw [norm_smul, Real.norm_of_nonneg hp,
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) _

def Controlled {r : ℕ} (G : ℕ → SchwartzMap (Coordinates r) ℂ)
    (F : SchwartzMap (Coordinates r) ℂ) : Prop :=
  (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (F x))) ∧
    ∃ k : ℝ, 0 ≤ k ∧ ∀ n x, ‖G n x‖ ≤ k * radial x

theorem controlled_of_tendsto {G : ℕ → SchwartzMap (Coordinates r) ℂ}
    {F : SchwartzMap (Coordinates r) ℂ} (hG : Tendsto G atTop (𝓝 F)) : Controlled G F := by
  constructor
  · intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs : Tendsto (fun n => G n - F) atTop (𝓝 0) := by
      simpa using (hG.sub (tendsto_const_nhds (x := F)))
    have hc : Continuous (fun f : SchwartzMap (Coordinates r) ℂ => SchwartzMap.seminorm ℝ 0 0 f) :=
      (schwartz_withSeminorms ℝ (Coordinates r) ℂ).continuous_seminorm (0,0)
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (G n - F).norm_le_seminorm ℝ x)
    simpa [Function.comp_def] using (hc.tendsto _).comp hs
  · obtain ⟨k,hk⟩ := ((decayCost_continuous r).tendsto F |>.comp hG).bddAbove_range
    exact ⟨k, (decayCost_nn (G 0)).trans (hk ⟨0,rfl⟩), fun n x =>
      (radial_bound (G n) x).trans (mul_le_mul_of_nonneg_right (hk ⟨n,rfl⟩) (radial_nn x))⟩

end Mimics
