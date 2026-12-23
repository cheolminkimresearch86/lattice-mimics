module
public import Mimics.RaySupport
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
open Pattern
variable {P : Measure Counts} {B : ℝ}

def StrongTest (b : ℝ) (N n : ℕ) (S : Finset ℤ) :=
  ∃ f : SchwartzMap ℝ ℂ, (∀ x, (f x).im = 0) ∧
    (∃ d < b, tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d) d) ∧
    (∀ j : ℤ, 0 ≤ (f j).re) ∧ (∀ i ∈ S, 0 < (f i).re) ∧
    (∀ j ∈ win n, j ∉ S → f j = 0) ∧
    ∃ i ∈ S, (∀ k ∈ S, (f i).re ≤ (f k).re) ∧
      ∀ j ∉ win n, (f j).re / (f i).re ≤ 1/(N:ℝ)^40 / (1+|(j:ℝ)|/(N:ℝ))^6

theorem strong_test (hp : (0:ℝ) < N) (h : Good N n K ρ S u v A) :
    StrongTest ((1-ρ)/2) N n S := by
  obtain ⟨f,hf,hb⟩ := local_width hp h
  have he (i : ℤ) : (f i).re = localized N n K S u v i := by rw [hf];rfl
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun i : ℤ => localized N n K S u v i) h.inhabited
  refine ⟨f,fun x => by rw [hf];rfl,⟨_,reserve_lt hp ρ,?_⟩,
    fun j => by rw [he];exact h.nn _,fun j hj => by rw [he];exact h.hit j hj,?_,i,hi,?_,?_⟩
  · rw [←SchwartzMap.fourier_coe]
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    exact abs_le.mp (le_of_not_gt fun h' => hξ (hb ξ h'))
  · intro j hj hj'
    simp only [hf,h.miss j hj hj',Complex.ofReal_zero]
  · intro j hj
    rw [he,he];exact hmin _ hj
  intro j hj
  rw [he,he,div_le_iff₀ (h.hit i hi),mul_comm]
  exact h.tail j hj i hi

theorem relax (hN : 1 ≤ (N:ℝ)) (j : ℤ) :
    1/(N:ℝ)^40 / scale N j ^ 6 ≤ envelope N j := by
  have hp : (0:ℝ) < N := by linarith
  have he : 1+|(j:ℝ)|/(N:ℝ)^7 ≤ scale N j := by
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp (le_self_pow₀ hN (by decide : 7 ≠ 0))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) he 6)

theorem to_index (hN : 1 ≤ (N:ℝ)) (h : StrongTest b N n S) : IndexTest b N n S := by
  obtain ⟨f,ha,hb,hc,hd,he,i,hi,hm,hf⟩ := h
  exact ⟨f,ha,hb,hc,hd,he,i,hi,hm,fun j hj => (hf j hj).trans (relax hN j)⟩

theorem to_physical (ha : 0 < a) (hw : a ≤ 1) (hN : 1 ≤ (N:ℝ))
    (he : (1-ρ)/2 = a*B) (h : Good N n K ρ S u v A) :
    WindowTest a 0 B N (win n) S (fun i => localized N n K S u v i) := by
  have ht := actual_band ha hw (lt_of_lt_of_le zero_lt_one hN) h
  rw [he,mul_div_cancel_left₀ _ ha.ne'] at ht
  refine ⟨ht,h.inside,h.nn,h.hit,h.miss,?_⟩
  intro j hj i hi
  rw [mul_comm]
  exact (h.tail j hj i hi).trans (mul_le_mul_of_nonneg_left (relax hN j) (h.nn i))

theorem proposition_6_1_strong (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ N : ℕ in atTop, ∃ T : ℕ → Finset (Finset ℤ),
      p ≤ P.real (rawUnion T N) ∧ ∀ n ∈ Icc N (2*N), ∀ S ∈ T n,
        S ⊆ win n ∧ S.Nonempty ∧ StrongTest (threshold P) N n S := by
  obtain ⟨c,C,K,H,_,_,_,_,hu⟩ := ray_sequences ha hp
  refine ⟨exp (-4*H^2)/12,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop 1] with N h hN
  refine ⟨dyadicFamily N H (rho P) c C,h.1,?_⟩
  intro n hn S hS
  obtain ⟨u,v,A,hd⟩ := h.2.2 n hn S hS
  exact ⟨hd.inside,hd.inhabited,strong_test (by exact_mod_cast (show 0 < N by omega)) hd⟩

theorem proposition_6_1_index (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ N : ℕ in atTop, ∃ A : ℕ → Finset (Finset ℤ),
      p ≤ P.real (rawUnion A N) ∧ ∀ n ∈ Icc N (2*N), ∀ S ∈ A n,
        S ⊆ win n ∧ S.Nonempty ∧ IndexTest (threshold P) N n S := by
  obtain ⟨p,hp',hu⟩ := proposition_6_1_strong ha hp
  refine ⟨p,hp',?_⟩
  filter_upwards [hu,eventually_ge_atTop 1] with N h hN
  obtain ⟨T,h1,h2⟩ := h
  refine ⟨T,h1,?_⟩
  intro n hn S hS
  obtain ⟨hs,ht,hd⟩ := h2 n hn S hS
  exact ⟨hs,ht,to_index (by exact_mod_cast hN) hd⟩

theorem proposition_6_1 (ha : 0 < a) (hB : 0 < B)
    (hw : a*(1+B) ≤ 1) (hp : Sampled a P) (he : threshold P = a*B) :
    Separates a B P := by
  classical
  have ha' : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  obtain ⟨c,C,K,H,_,_,_,_,hu⟩ := ray_sequences ha' hp
  refine ⟨exp (-4*H^2)/12,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop 1] with N h hN
  let T := dyadicFamily N H (rho P) c C
  have ht : ∀ n ∈ Icc N (2*N), ∀ S ∈ T n, ∃ F, WindowTest a 0 B N (win n) S F := by
    intro n hn S hS
    obtain ⟨u,v,A,hd⟩ := h.2.2 n hn S hS
    exact ⟨_,to_physical ha ha'.2.le (by exact_mod_cast hN) he hd⟩
  choose! F hF using ht
  exact ⟨T,F,h.1,fun n hn S hs => ⟨(dyadic_family_iff.mp hs).2.1,hF n hn S hs⟩⟩
end Mimics.Rays

namespace Mimics
theorem theorem_C_rays : TheoremC :=
  Endpoint.reduce_equality.mpr fun _ _ ha hb hw _ hp he =>
    Averaging.from_masks ha hb hw hp (Rays.proposition_6_1 ha hb hw hp he)

theorem classification_110_rays : ClassificationGoal :=
  ⟨reference, theorem_A, theorem_B_projection, theorem_C_rays⟩
end Mimics
