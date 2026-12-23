module
public import Revision.Route
public import Mimics.KExponential

@[expose] public section
noncomputable section
open MeasureTheory Set Work2.Model
open scoped FourierTransform
namespace Mimics
set_option maxHeartbeats 800000
variable {R B : ℝ} {X : Measure Config}
open Paper

/-- The test majorizes the count on [s,t] with the reference point at c. -/
theorem centered_falling_le_test (g : Envelope B R) (C : Config) (s t c : ℝ)
    (hl : c-s ≤ R) (ht : t-c ≤ R) (n : ℕ)
    (hs : Summable (fun l : Fin (n+1) ↪ C.Label => g.test c n (fun i => (l i).1))) :
    falling s t (n+1) C ≤ (C.factorialSum (g.test c n)).re := by
  let L := ↥(labelsIn C s t)
  let e (l : Fin (n+1) ↪ L) : Fin (n+1) ↪ C.Label := l.trans (Function.Embedding.subtype _)
  have he : Function.Injective e := by
    intro a b hab
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    exact DFunLike.congr_fun hab i
  have hk (l : Fin (n+1) ↪ L) : 1 ≤ ∏ i, g.w ((e l i).1 - c) := by
    calc
      1 = ∏ _ : Fin (n+1), (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (by intros; norm_num) (fun i _ => ?_)
    have h : (e l i).1 ∈ Icc s t := (labelsIn_mem C s t _).mp (l i).2
    apply g.cover
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have ha : Summable (fun l : Fin (n+1) ↪ C.Label => ∏ i, g.w ((l i).1 - c)) := by
    apply Complex.summable_ofReal.mp
    simpa only [Envelope.test_apply] using! hs
  have hb := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin (n+1) ↪ L => (1:ℝ))
      (g := fun l : Fin (n+1) ↪ C.Label => ∏ i, g.w ((l i).1 - c)) e he
      (fun l _ => Finset.prod_nonneg fun i _ => g.nn _) hk (hasSum_fintype _).summable ha
  unfold Config.factorialSum
  simp_rw [Envelope.test_apply, ← Complex.ofReal_tsum, Complex.ofReal_re]
  simpa [tsum_fintype,L,Fintype.card_embedding_eq,falling,localN] using! hb

/-- Exact L¹ constant. The integration interval can be translated arbitrarily. -/
theorem centered_factorial_moment {r : ℕ} (hr : 0 < r) (h : AtOrder B X r)
    (g : Envelope B R) (s t c : ℝ) (hl : c-s ≤ R) (ht : t-c ≤ R) :
    Integrable (falling s t r) X ∧ (∫ C, falling s t r C ∂X) ≤ g.mass^r := by
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨hs,hi,he⟩ := h _ (g.test_box c n)
    have hb : ∀ᵐ C ∂X, falling s t (n+1) C ≤ (C.factorialSum (g.test c n)).re := by
      filter_upwards [hs] with C hC
      exact centered_falling_le_test g C s t c hl ht n hC
    have hInt : Integrable (falling s t (n+1)) X := by
      apply hi.re.mono' (measurable_falling _ _ _).aestronglyMeasurable
      filter_upwards [hb] with C hC
      rw [Real.norm_of_nonneg (by unfold falling; positivity : 0 ≤ falling s t (n+1) C)]
      exact hC
    refine ⟨hInt, (integral_mono_ae hInt hi.re hb).trans ?_⟩
    rw [integral_re hi, he]
    exact g.reference c n

def envelopeScale (g : Envelope 1 R) {r : ℕ} (hr : 0 < r) : Envelope (1/(r:ℝ)) R where
  f := stretch g.f (by exact_mod_cast hr : 0 < (r:ℝ))
  w x := g.w ((r:ℝ)⁻¹ * x)
  eq _ := g.eq _
  nn _ := g.nn _
  cover x hx := by
    apply g.cover
    rw [abs_mul,abs_inv,abs_of_pos (show (0:ℝ) < r by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast hr : (1:ℝ) ≤ r))).trans hx
  d := g.d / r
  strict := div_lt_div_of_pos_right g.strict (by positivity)
  band := by
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    have hy : (r:ℝ)*ξ ∈ tsupport (𝓕 (g.f : ℝ → ℂ)) := by
      apply subset_tsupport
      intro hz
      exact hξ (by rw [stretch_fourier,hz,smul_zero])
    have hh := abs_le.mpr (g.band hy)
    rw [abs_mul,abs_of_pos (by positivity : 0<(r:ℝ)),mul_comm] at hh
    exact abs_le.mp ((le_div_iff₀ (by positivity)).mpr hh)

theorem mass_dilated (g : Envelope 1 R) {r : ℕ} (hr : 0 < r) :
    (envelopeScale g hr).mass = (r:ℝ)*g.mass := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ => ‖g.f x‖) (r:ℝ)⁻¹
  rw [inv_inv,abs_of_pos (by positivity : 0<(r:ℝ)),smul_eq_mul] at h
  exact h

namespace HalfTest
theorem translated_factorial (h : KLaw X) (g : Envelope 1 R)
    (c t : ℝ) {r : ℕ} (hr : 0 < r) :
    Integrable (falling (c+t-R) (c+t+R) r) X ∧
    (∫ C, falling (c+t-R) (c+t+R) r C ∂X) ≤ ((r:ℝ)*g.mass)^r := by
  rw [← mass_dilated g hr]
  exact centered_factorial_moment hr (narrow h hr) (envelopeScale g hr)
    (c+t-R) (c+t+R) (c+t) (by linarith) (by linarith)
end HalfTest
end Mimics
