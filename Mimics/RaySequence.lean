module
public import Mimics.RayTail
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

def localized (N n K : ℕ) (S : Finset ℤ) (u v : ℕ → ℝ) (x : ℝ) :=
  line (rootsInside n K S) (odd u) (odd v) x * taper N x

theorem localized_tail (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hK : K < N)
    (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1) (hs : S ⊆ Pattern.win n)
    (ht : S.Nonempty) (hk : 2 ≤ K) {A C : ℝ} (h : RayData N n K ρ S u v A)
    (hi : i ∈ S) (hgain : 75*log N ≤ potential (radius n K) (field N n K ρ S) i)
    (j : ℤ) (hj : j ∉ Pattern.win n) (hb : taper N j * scale N j ^ 10 ≤ C)
    (hc : 2*exp 32*5^4*C ≤ (N:ℝ)^27) :
    localized N n K S u v j ≤ localized N n K S u v i *
      (1/(N:ℝ)^40 / scale N j ^ 6) := by
  have hp : 0 < (N:ℝ) := by linarith
  let P := line (rootsInside n K S) (odd u) (odd v)
  have he := exterior hN hn hK hm hs ht hk h hi hgain j hj
  have hz : 0 ≤ taper N j := Work2.Cutoffs.chi_nonneg _
  have h0 := positive_scale N j
  have ha := taper_low hp hn (hs hi)
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*exp 32*5^4)
  change P j * taper N j ≤ P i * taper N i * _
  apply (mul_le_mul_of_nonneg_right he hz).trans
  rw [mul_assoc,mul_assoc (P i)]
  apply mul_le_mul_of_nonneg_left _ (h.nn i)
  calc
    _ = (2*exp 32*5^4*(taper N j * scale N j ^ 10)) / (2*(N:ℝ)^67 * scale N j ^ 6) := by
      field_simp
    _ ≤ (N:ℝ)^27 / (2*(N:ℝ)^67 * scale N j ^ 6) :=
      div_le_div_of_nonneg_right (hh.trans hc) (by positivity)
    _ = 1/2 * (1/(N:ℝ)^40 / scale N j ^ 6) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)

structure Good (N n K : ℕ) (ρ : ℝ) (S : Finset ℤ) (u v : ℕ → ℝ) (A : ℝ) : Prop where
  density_bounds : density N ρ ∈ Set.Ioc (0:ℝ) 1
  inside : S ⊆ Pattern.win n
  inhabited : S.Nonempty
  guard : 2 ≤ K
  data : RayData N n K ρ S u v A
  nn : ∀ j : ℤ, 0 ≤ localized N n K S u v j
  hit : ∀ i ∈ S, 0 < localized N n K S u v i
  miss : ∀ i ∈ Pattern.win n, i ∉ S → localized N n K S u v i = 0
  tail : ∀ j : ℤ, j ∉ Pattern.win n → ∀ i ∈ S, localized N n K S u v j ≤
    localized N n K S u v i * (1/(N:ℝ)^40 / scale N j ^ 6)

variable {a : ℝ} {P : Measure Counts}
theorem ray_sequences (ha : a ∈ Set.Ioo (0:ℝ) 1) (hP : Sampled a P) :
    ∃ (c C : ℝ) (K : ℕ) (H : ℝ), 0<c ∧ 0<C ∧ 2 ≤ K ∧ 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (dyadicFamily N H (rho P) c C) N) ∧ K < N ∧
      ∀ n ∈ Icc N (2*N), ∀ S ∈ dyadicFamily N H (rho P) c C n,
        ∃ u v A, Good N n K (rho P) S u v A := by
  obtain ⟨c,C,K,H,hc,hC,hK,hH,hu⟩ := ray_windows ha hP 75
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
end Mimics.Rays
