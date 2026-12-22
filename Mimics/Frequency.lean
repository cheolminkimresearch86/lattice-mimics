module

public import Mimics.EdgeShift

@[expose] public section
/-! Each coordinate enters one row and one column in each term of the
determinant. The resulting radius bound includes equality in the vanishing
region. It never counts the number of permutation cycles. -/
noncomputable section
open Work2 Work2.Model MeasureTheory Filter Set
namespace Mimics.Sampling

variable {r : ℕ} {d b : ℝ} {f : Coordinates r → ℂ}

def part (d : ℝ) (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
    (f : Coordinates r → ℂ) (x : Coordinates r) :=
  f x * ∏ i ∈ S, (sineKernel (d * (x (σ i) - x i)) : ℂ)

def budget (d : ℝ) (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r)) (k : Fin r) :=
  ∑ i ∈ S, charge d k (σ i) i

theorem budget_full (d : ℝ) (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    budget d σ Finset.univ k = d := by
  unfold budget charge
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => if k = i then d/2 else 0)]
  simp

theorem part_empty (d : ℝ) (σ : Equiv.Perm (Fin r)) (g : Coordinates r → ℂ) :
    part d σ ∅ g = g := by funext x; simp [part]

theorem part_insert (d : ℝ) (σ : Equiv.Perm (Fin r)) {S : Finset (Fin r)}
    {i : Fin r} (hi : i ∉ S) (f : Coordinates r → ℂ) :
    part d σ (insert i S) f = attach d (σ i) i (part d σ S f) := by
  funext x
  rw [part, Finset.prod_insert hi, attach, part]
  ring

theorem part_regular (d : ℝ) (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
    (hf : Continuous f) (hi : Integrable f) :
    Continuous (part d σ S f) ∧ Integrable (part d σ S f) := by
  induction S using Finset.induction_on with
  | empty => simpa only [part_empty] using And.intro hf hi
  | @insert i S h ih =>
    rw [part_insert _ _ h]
    exact ⟨attach_cont ih.1 _ _ _, attach_int ih.1 ih.2 _ _ _⟩

theorem part_vanish (hd : 0 ≤ d) (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
    (hf : Continuous f) (hi : Integrable f) (k : Fin r)
    (hb : ∀ ξ : Coordinates r, b ≤ |ξ k| → Work2.Model.fourier f ξ = 0)
    (ξ : Coordinates r) (hξ : b + budget d σ S k ≤ |ξ k|) :
    Work2.Model.fourier (part d σ S f) ξ = 0 := by
  induction S using Finset.induction_on generalizing ξ with
  | empty => simpa only [part_empty] using hb ξ (by simpa [budget] using hξ)
  | @insert i S he ih =>
    have hr := part_regular d σ S hf hi
    rw [part_insert _ _ he, attach_fourier hr.1 hr.2]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply ih
    rw [Pi.sub_apply]
    have hh : budget d σ (insert i S) k = charge d k (σ i) i + budget d σ S k :=
      Finset.sum_insert he
    rw [hh] at hξ
    linarith [delta_bound hd ht (σ i) i k, abs_sub_abs_le_abs_sub (ξ k) (delta d t (σ i) i k)]

theorem dilated_band {B : ℝ} {F : SchwartzMap (Coordinates r) ℂ}
    (hF : Box B F) (hd : 0 < d) (k : Fin r) (ξ : Coordinates r)
    (hξ : d * B ≤ |ξ k|) : Work2.Model.fourier (dilated F d hd) ξ = 0 := by
  rw [dilated_fourier]
  have hn : d⁻¹ • ξ ∉ tsupport (Work2.Model.fourier F) := by
    intro h
    have ht := hF.2 _ h k
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hd, inv_mul_lt_iff₀ hd] at ht
    exact hξ.not_gt ht
  rw [image_eq_zero_of_notMem_tsupport hn, smul_zero]

theorem nonzero_site {k : Sites r} (hk : k ≠ 0) : ∃ i, 1 ≤ |vec k i| := by
  by_contra! h
  apply hk
  ext i
  have hu : |k i| < 1 := by exact_mod_cast (show |(k i : ℝ)| < 1 from h i)
  rw [abs_lt] at hu
  change k i = 0
  omega

theorem permutation_vanish {B : ℝ} {F : SchwartzMap (Coordinates r) ℂ}
    (hF : Box B F) (hd : 0 < d) (hw : d * (1 + B) ≤ 1)
    (σ : Equiv.Perm (Fin r)) (k : Sites r) (hk : k ≠ 0) :
    Work2.Model.fourier (part d σ Finset.univ (dilated F d hd)) (vec k) = 0 := by
  obtain ⟨i,hi⟩ := nonzero_site hk
  apply part_vanish hd.le _ _ (dilated F d hd).continuous (dilated F d hd).integrable i
    (dilated_band hF hd i)
  rw [budget_full]
  linarith

end Mimics.Sampling
