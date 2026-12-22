module

public import Mimics.Density
public import Mimics.Translations
public import Work2.W9MomentMajorant

@[expose] public section
/-! An all-order family of actual box tests. The W17 W9 taper now covers
an arbitrary radius. One width works for every order and every location. -/
noncomputable section
open MeasureTheory Set Work2 Work2.Arithmetic Work2.Cutoffs Work2.W8 Work2.Model
open scoped FourierTransform
namespace Mimics

structure Envelope (B R : ℝ) where
  f : SchwartzMap ℝ ℂ
  w : ℝ → ℝ
  eq : ∀ x, f x = (w x : ℂ)
  nn : ∀ x, 0 ≤ w x
  cover : ∀ x, |x| ≤ R → 1 ≤ w x
  d : ℝ
  strict : d < B
  band : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-d) d

variable {B R : ℝ}

def Envelope.mass (g : Envelope B R) := ∫ x, ‖g.f x‖

theorem Envelope.mass_eq (g : Envelope B R) : g.mass = ∫ x, g.w x := by
  simp only [Envelope.mass, g.eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g.nn _)]

theorem Envelope.mass_nn (g : Envelope B R) : 0 ≤ g.mass :=
  integral_nonneg fun _ => norm_nonneg _

def Envelope.test (g : Envelope B R) (s : ℝ) (n : ℕ) : SchwartzMap (Coordinates (n+1)) ℂ :=
  translated (cellTensor g.f n) (fun _ => -s)

theorem Envelope.test_box (g : Envelope B R) (s : ℝ) (n : ℕ) : Box B (g.test s n) :=
  translated_box (tensor_box g.f g.band n g.strict) _

theorem Envelope.test_apply (g : Envelope B R) (s : ℝ) (n : ℕ) (x : Coordinates (n+1)) :
    g.test s n x = ((∏ i, g.w (x i - s) : ℝ) : ℂ) := by
  simp only [test, translated_apply, cellTensor_apply, Pi.add_apply, ← sub_eq_add_neg,
    g.eq, Complex.ofReal_prod]

theorem Envelope.reference (g : Envelope B R) (s : ℝ) (n : ℕ) :
    (∫ x, g.test s n x * (sineDensity x : ℂ)).re ≤ g.mass^(n+1) := by
  unfold test
  rw [reference_translate]
  apply (Complex.re_le_norm _).trans
  apply (reference_bound _).trans
  simp_rw [cellTensor_apply, norm_prod]
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin (n+1)) (E := fun _ => ℝ)
      (fun _ x => ‖g.f x‖)]
  simp [Envelope.mass]

/-- W17, W9MomentMajorant.momentWeight_lower with the full usable interval. -/
theorem momentWeight_wide (m : ℕ) (hm : 0<m) {x : ℝ} (hx : |x| ≤ (m:ℝ)/2) : 1≤momentWeight m x := by
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have h₂ : |x/(2*m)|≤1/4 := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*(m:ℝ)),div_le_iff₀ (by positivity)];linarith
  have h₃ : |x/(100*m)|≤1/200 := by
    rw [abs_div,abs_of_pos (by positivity : 0<100*(m:ℝ)),div_le_iff₀ (by positivity)];linarith
  have hπ : |Real.pi*(x/(2*m))|≤1 := by rw [abs_mul,abs_of_pos Real.pi_pos];nlinarith [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le, Real.pi_lt_four]
  have hq := pow_le_pow_left₀ (abs_nonneg _) hπ 2
  rw [sq_abs,one_pow] at hq
  have hS : 5/6≤sineKernel (x/(2*m)) := by linarith [sinc_taylor_lower (x/(2*m))]
  have hχ : 24/25≤chi (x/(100*m)) := by
    have hh := (abs_le.mp (chi_error (x/(100*m)))).2
    nlinarith [mul_le_mul_of_nonneg_left h₃ Real.pi_pos.le,Real.pi_lt_four]
  exact (by norm_num : (1:ℝ)≤2*(5/6)^2*(24/25)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/6) hS 2) (by norm_num)) hχ (by norm_num) (by positivity))


theorem envelope_exists (hB : 0 < B) (R : ℝ) :
    ∃ (m : ℕ) (g : Envelope B R), 0 < m ∧ 2*R < m ∧
      51 / (100*(m:ℝ)) < B ∧ g.mass ≤ 4*m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2*R) (1/B))
  obtain ⟨hr,hb⟩ := max_lt_iff.mp hm
  have hp : 0 < (m:ℝ) := lt_trans (by positivity) hb
  have hn : 0 < m := by exact_mod_cast hp
  have hd : 51 / (100*(m:ℝ)) < B := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hB] at hb
    nlinarith
  let g : Envelope B R :=
    ⟨momentMajorant m hn, momentWeight m, momentMajorant_apply m hn, momentWeight_nonneg m,
     fun _ hx => momentWeight_wide m hn (by linarith), _, hd, momentMajorant_band m hn⟩
  refine ⟨m,g,hn,hr,hd,?_⟩
  rw [g.mass_eq]
  exact momentWeight_integral m hn

end Mimics
