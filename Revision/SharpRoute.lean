module
public import Revision.Selection
public import Mimics.RayClassification
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
/- Adapt the window implications of Classification110, RayProduct, RaySequence
and RayClassification to the conditional one-eighth bound from the manuscript. -/
namespace Mimics.Endpoint
open Pattern
set_option maxHeartbeats 1500000
variable {a : ℝ} {P : Measure Counts}

theorem eligible_union_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (family N H (rho P) c C) N) := by
  let _ := hp.1
  obtain ⟨c,C,hc,hC,h⟩ := Seven.lemma_7_1_eighth ha hp
  exact ⟨c,C,hc,hC,fun H hH => (h H hH).mono fun _ hN =>
    hN.trans (measureReal_mono event_cover)⟩

theorem dyadic_union_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) := by
  let _ := hp.1
  obtain ⟨c,C,hc,hC,h⟩ := eligible_union_eighth ha hp
  refine ⟨c,C,hc,hC,fun H hH => ?_⟩
  filter_upwards [h H hH] with N hN
  apply hN.trans
  refine measureReal_mono ?_
  rintro X ⟨n,hn,hh⟩
  exact ⟨n,hn,dyadic_family_iff.mpr (eligible_dyadic (family_iff.mp hh))⟩

end Mimics.Endpoint

namespace Mimics.Rays
open Endpoint Scalar Pattern
set_option maxHeartbeats 1600000
variable {a : ℝ} {P : Measure Counts}

theorem ray_windows_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hP : Sampled a P) (L : ℝ) :
    ∃ (c C : ℝ) (K : ℕ) (H : ℝ), 0<c ∧ 0<C ∧ 2 ≤ K ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧ K < N ∧
      ∀ n ∈ Icc N (2*N), ∀ S ∈ dyadicFamily N H (rho P) c C n,
        S ⊆ win n ∧ S.Nonempty ∧
        (∀ i ∈ S, L*log N ≤ potential (Endpoint.radius n K) (field N n K (rho P) S) i) ∧
        ∃ u v A, RayData N n K (rho P) S u v A := by
  obtain ⟨c,C,hc,hC,hu⟩ := dyadic_union_eighth ha hP
  have hr : rho P ∈ Set.Ico (0:ℝ) 1 := ⟨(Gaps.rho_pos ha hP).le,(Gaps.rho_lt ha hP).trans ha.2⟩
  obtain ⟨K,hK,H,hH,hh⟩ := prescribed_gain_dyadic hr hc hC L
  refine ⟨c,C,K,H,hc,hC,hK,hH,?_⟩
  filter_upwards [hu H hH,hh,gain_ready K H hr,density_eventually hr.2] with N h1 h h0 h2
  refine ⟨h1,h0.1,?_⟩
  intro n hn S hS
  have hs := dyadic_family_iff.mp hS
  obtain ⟨hp,hl⟩ := h n hn S hs
  exact ⟨hs.1,hs.2.1,hl,ray_data hs.1 hs.2.1 hK
    ⟨by linarith [hr.2],h0.2.2.2.2⟩ hp⟩

theorem ray_sequences_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hP : Sampled a P) :
    ∃ (c C : ℝ) (K : ℕ) (H : ℝ), 0<c ∧ 0<C ∧ 2 ≤ K ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧ K < N ∧
      ∀ n ∈ Icc N (2*N), ∀ S ∈ dyadicFamily N H (rho P) c C n,
        ∃ u v A, Good N n K (rho P) S u v A := by
  obtain ⟨c,C,K,H,hc,hC,hK,hH,hu⟩ := ray_windows_eighth ha hP 75
  have hr : rho P ∈ Set.Ico (0:ℝ) 1 := ⟨(Gaps.rho_pos ha hP).le,(Gaps.rho_lt ha hP).trans ha.2⟩
  obtain ⟨B,_,hb⟩ := taper_bound
  refine ⟨c,C,K,H,hc,hC,hK,hH,?_⟩
  filter_upwards [hu,gain_ready K H hr,density_eventually hr.2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*exp 32*5^4*B)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16:ℝ))]
    with N h h0 h2 h3 hN
  have hp : (0:ℝ) < N := by linarith
  have hm : density N (rho P) ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [hr.2],h0.2.2.2.2⟩
  have hq := h3.trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ N) (by decide : 27 ≠ 0))
  refine ⟨h.1,h.2.1,?_⟩
  intro n hn S hS
  obtain ⟨hs,ht,hg,u,v,A,hd⟩ := h.2.2 n hn S hS
  have hn' := (mem_Icc.mp hn).2
  refine ⟨u,v,A,hm,hs,ht,hK,hd,fun j => mul_nonneg (hd.nn j) (Work2.Cutoffs.chi_nonneg _),
    fun i hi => mul_pos (hd.hit i hi) (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (taper_low hp hn' (hs hi))),?_,?_⟩
  · intro i hi hj
    have hx := (window_abs hi).trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) K))
    rw [localized,hd.miss i hx hj,zero_mul]
  intro j hj i hi
  exact localized_tail hN hn' h.2.1 hm hs ht hK hd hi (hg i hi) j hj (hb N hp j) hq

theorem proposition_5_2_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ N : ℕ in atTop, ∃ T : ℕ → Finset (Finset ℤ),
      p ≤ P.real (rawUnion T N) ∧ ∀ n ∈ Icc N (2*N), ∀ S ∈ T n,
        S ⊆ win n ∧ S.Nonempty ∧ StrongTest (threshold P) N n S := by
  obtain ⟨c,C,K,H,_,_,_,_,hu⟩ := ray_sequences_eighth ha hp
  refine ⟨exp (-4*H^2)/12,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop 1] with N h hN
  refine ⟨dyadicFamily N H (rho P) c C,h.1,?_⟩
  intro n hn S hS
  obtain ⟨u,v,A,hd⟩ := h.2.2 n hn S hS
  exact ⟨hd.inside,hd.inhabited,strong_test (by exact_mod_cast (show 0 < N by omega)) hd⟩
end Mimics.Rays
