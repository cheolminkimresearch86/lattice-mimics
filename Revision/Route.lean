module
public import Revision.Limits
public import Revision.SharpRoute
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped FourierTransform

namespace Mimics.Paper
open Endpoint Pattern
set_option maxHeartbeats 1100000
variable {a B b : ℝ} {N n : ℕ} {S : Finset ℤ} {P : Measure Counts}

def pullScale (a : ℝ) (ha : 0 < a) : ℝ ≃L[ℝ] ℝ where
  toFun x := a⁻¹ * x
  invFun x := a * x
  left_inv x := mul_inv_cancel_left₀ ha.ne' x
  right_inv x := inv_mul_cancel_left₀ ha.ne' x
  map_add' x y := mul_add _ _ _
  map_smul' r x := by simp only [smul_eq_mul, RingHom.id_apply];ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stretch (f : SchwartzMap ℝ ℂ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (pullScale a ha) f

theorem stretch_fourier (f : SchwartzMap ℝ ℂ) (ha : 0 < a) (ξ : ℝ) :
    𝓕 (stretch f ha : ℝ → ℂ) ξ = a • 𝓕 (f : ℝ → ℂ) (a*ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => Complex.exp (((-2*π*y*(a*ξ) : ℝ) : ℂ) * Complex.I) • f y) a⁻¹
  rw [inv_inv, abs_of_pos ha] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [show -2*π*(a⁻¹*x)*(a*ξ) = -2*π*x*ξ by field_simp]
  rfl

/-- Converts a real Schwartz test on the index line to a physical BandSeq. -/
theorem index_band (ha : 0 < a) {f : SchwartzMap ℝ ℂ}
    (hr : ∀ x, (f x).im = 0)
    (hb : ∃ d < a*B, tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-d) d) :
    BandSeq a 0 B (fun i => (f i).re) := by
  obtain ⟨d,hd,hs⟩ := hb
  refine ⟨stretch f ha,?_,d/a,(div_lt_iff₀ ha).mpr (by rwa [mul_comm B]),?_⟩
  · intro i
    change f (a⁻¹ * (a*((i:ℝ)+0))) = _
    rw [add_zero,inv_mul_cancel_left₀ ha.ne']
    exact Complex.ext rfl (by simp [hr])
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  have hy : a*ξ ∈ tsupport (𝓕 (f : ℝ → ℂ)) := by
    apply subset_tsupport
    intro hz
    exact hξ (by rw [stretch_fourier,hz,smul_zero])
  have hh := abs_le.mpr (hs hy)
  rw [abs_mul,abs_of_pos ha,mul_comm] at hh
  exact abs_le.mp ((le_div_iff₀ ha).mpr hh)

/-- No analytic construction is assumed beyond the statement of Proposition 5.2. -/
theorem strong_to_window (ha : 0 < a) (hN : 1 ≤ (N:ℝ))
    (hS : S ⊆ win n) (h : Rays.StrongTest (a*B) N n S) :
    ∃ U, WindowTest a 0 B N (win n) S U := by
  obtain ⟨f,hr,hb,hn,hp,hv,i,hi,hm,ht⟩ := h
  refine ⟨_,index_band ha hr hb,hS,hn,hp,fun j hj ho => by simp [hv j hj ho],?_⟩
  intro j hj k hk
  have h1 := (div_le_iff₀ (hp i hi)).mp ((ht j hj).trans (Rays.relax hN j))
  exact h1.trans (mul_le_mul_of_nonneg_left (hm k hk) (by unfold envelope; positivity))

theorem proposition_5_2_to_separation (ha : 0 < a) (hb : 0 < B)
    (hw : a*(1+B) ≤ 1) (hp : Sampled a P) (he : threshold P = a*B) :
    Separates a B P := by
  classical
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  obtain ⟨p,hp',ht⟩ := Rays.proposition_5_2_eighth ha' hp
  refine ⟨p,hp',?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with N h hN
  obtain ⟨T,h1,h2⟩ := h
  have hh : ∀ n ∈ Finset.Icc N (2*N), ∀ s ∈ T n,
      ∃ U, WindowTest a 0 B N (win n) s U := by
    intro n hn s hs
    obtain ⟨sub,_,st⟩ := h2 n hn s hs
    rw [he] at st
    exact strong_to_window ha (by exact_mod_cast hN) sub st
  choose! F hF using hh
  exact ⟨T,F,h1,fun n hn s hs => ⟨(h2 n hn s hs).2.1,hF n hn s hs⟩⟩

theorem theorem_C_main : TheoremC :=
  Endpoint.reduce_equality.mpr fun _ _ ha hb hw _ hp he =>
    Averaging.unique_from_separation ha hb hw hp (proposition_5_2_to_separation ha hb hw hp he)

theorem classification_main : ClassificationGoal :=
  ⟨reference, theorem_A, theorem_B_projection, theorem_C_main⟩

end Mimics.Paper
