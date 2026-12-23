module

public import Mimics.SevenSelection
public import Mimics.FiniteWindow
public import Mimics.ProjectionLift
public import Mimics.Correspondence15
public import Mimics.IndexWindows

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000
open MeasureTheory Filter Topology Pattern
variable {N n : ℕ} {S : Finset ℤ} {H ρ c C : ℝ} {a B : ℝ} {P : Measure Counts}

theorem eligible_union_seven (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (family N H (rho P) c C) N) := by
  let _ := hp.1
  obtain ⟨c,C,hc,hC,h⟩ := Seven.lemma_7_1 ha hp
  exact ⟨c,C,hc,hC,fun H hH => (h H hH).mono fun _ hN =>
    hN.trans (measureReal_mono event_cover)⟩

theorem dyadic_union_seven (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) := by
  let _ := hp.1
  obtain ⟨c,C,hc,hC,h⟩ := eligible_union_seven ha hp
  refine ⟨c,C,hc,hC,fun H hH => ?_⟩
  filter_upwards [h H hH] with N hN
  apply hN.trans
  refine measureReal_mono ?_
  rintro X ⟨n,hn,hh⟩
  exact ⟨n,hn,dyadic_family_iff.mpr (eligible_dyadic (family_iff.mp hh))⟩

/-- The same family of all dyadically admissible nonempty windows works
for both the index and physical normalizations. -/
theorem dyadic_masks_seven (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C H : ℝ, 0<c ∧ 0<C ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧
      ∀ n ∈ Icc N (2*N), ∀ S, DyadicEligible N n H (rho P) c C S →
        ∃ K : ℕ, K < N ∧ 2 ≤ K ∧ density N (rho P) ∈ Set.Icc (0:ℝ) 1 ∧ (1024:ℝ) ≤ N ∧
          ∃ Z, RoundedProduct N n K (N^7) (rho P) S Z := by
  obtain ⟨c,C,hc,hC,hu⟩ := dyadic_union_seven ha hp
  have hr : rho P ∈ Set.Ico (0:ℝ) 1 := ⟨(Gaps.rho_pos ha hp).le,(Gaps.rho_lt ha hp).trans ha.2⟩
  obtain ⟨K,hK,H,hH,hh⟩ := prescribed_gain_dyadic hr hc hC 25000
  refine ⟨c,C,H,hc,hC,hH,?_⟩
  filter_upwards [hu H hH,hh,gain_ready K H hr,eventually_ge_atTop 1024] with N h1 h h0 hN
  refine ⟨h1,?_⟩
  intro n hn S hs
  have hN' : (1024:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hk,_,_,hm⟩ := h0
  obtain ⟨hp',hl⟩ := h n hn S hs
  have hn' := (Finset.mem_Icc.mp hn).2
  exact ⟨K,hk,hK,hm,hN',rounded_product (by linarith : (16:ℝ) ≤ N) rfl hn' hk hK hm
    hs.1 hs.2.1 hp' hl⟩

theorem proposition_6_1_index_dyadic_seven (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C H : ℝ, 0<c ∧ 0<C ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧
      ∀ n ∈ Icc N (2*N), ∀ S ∈ dyadicFamily N H (rho P) c C n,
        S ⊆ win n ∧ S.Nonempty ∧ IndexTest (threshold P) N n S := by
  obtain ⟨c,C,H,hc,hC,hH,hu⟩ := dyadic_masks_seven ha hp
  refine ⟨c,C,H,hc,hC,hH,?_⟩
  filter_upwards [hu] with N h
  refine ⟨h.1,?_⟩
  intro n hn S hS
  have hs := dyadic_family_iff.mp hS
  obtain ⟨_,hk,_,hm,hN,Z,hz⟩ := h.2 n hn S hs
  exact ⟨hs.1,hs.2.1,index_test hN rfl (mem_Icc.mp hn).2 hk hm hs.1 hs.2.1 hz⟩

theorem proposition_6_1_dyadic_seven (ha : 0 < a) (hB : 0 < B)
    (hw : a*(1+B) ≤ 1) (hp : Sampled a P) (he : threshold P = a*B) :
    Separates a B P := by
  classical
  have ha' : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  obtain ⟨c,C,H,_,_,_,hu⟩ := dyadic_masks_seven ha' hp
  refine ⟨exp (-4*H^2)/12,by positivity,?_⟩
  filter_upwards [hu] with N h
  let A := dyadicFamily N H (rho P) c C
  have ht : ∀ n ∈ Icc N (2*N), ∀ S ∈ A n, ∃ F, WindowTest a 0 B N (win n) S F := by
    intro n hn S hS
    have hs := dyadic_family_iff.mp hS
    obtain ⟨_,hk,_,hm,hN,Z,hz⟩ := h.2 n hn S hs
    exact ⟨_,local_test ha he hN rfl (mem_Icc.mp hn).2 hk hm hs.1 hz⟩
  choose! F hF using ht
  exact ⟨A,F,h.1,fun n hn S hs => ⟨(dyadic_family_iff.mp hs).2.1,hF n hn S hs⟩⟩

end Mimics.Endpoint

namespace Mimics

theorem theorem_C_seven : TheoremC :=
  Endpoint.reduce_equality.mpr fun _ _ ha hb hw _ hp he =>
    Averaging.from_masks ha hb hw hp (Endpoint.proposition_6_1_dyadic_seven ha hb hw hp he)

theorem classification_110 : ClassificationGoal :=
  ⟨reference, theorem_A, theorem_B_projection, theorem_C_seven⟩

end Mimics
