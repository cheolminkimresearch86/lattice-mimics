module

public import Mimics.CriticalTests

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Work2 Work2.Cutoffs Work2.Model
variable {B : ℝ} {o : ℤ}

open scoped FourierTransform

def IndexTest (b : ℝ) (N n : ℕ) (S : Finset ℤ) :=
  ∃ f : SchwartzMap ℝ ℂ, (∀ x, (f x).im = 0) ∧
    (∃ d < b, tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d) d) ∧
    (∀ j : ℤ, 0 ≤ (f j).re) ∧ (∀ i ∈ S, 0 < (f i).re) ∧
    (∀ j ∈ win n, j ∉ S → f j = 0) ∧
    ∃ i ∈ S, (∀ k ∈ S, (f i).re ≤ (f k).re) ∧
      ∀ j ∉ win n, (f j).re / (f i).re ≤ 1/(N:ℝ)^40 / (1+|(j:ℝ)|/(N:ℝ)^7)^6

theorem index_test (hN : (1024:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ win n) (ht : S.Nonempty)
    (hz : RoundedProduct N n K M ρ S Z) : IndexTest ((1-ρ)/2) N n S := by
  have hM : 0 < M := by rw [he];exact pow_pos (Nat.cast_pos (α:=ℝ) |>.mp (by linarith)) _
  have h := local_test one_pos (show (1-ρ)/2=1*((1-ρ)/2) by ring) hN he hn hk hm hs hz
  have hw := (local_width one_pos hM N).list one_pos hM Z 0
  obtain ⟨f,hf,hb⟩ := hw
  simp only [div_one,add_zero] at hf hb
  have hval (j : ℤ) : (f j).re = testSeq N M Z j := by rw [hf];rfl
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (testSeq N M Z) ht
  refine ⟨f,fun x => by rw [hf];rfl,⟨_,round_width (by linarith : (16:ℝ) ≤ N) he hz.count,?_⟩,
    fun j => by rw [hval];exact h.nn j,fun j hj => by rw [hval];exact h.pos j hj,?_,i,hi,?_,?_⟩
  · rw [←SchwartzMap.fourier_coe]
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    exact abs_le.mp (le_of_not_gt fun h' => hξ (hb ξ h'))
  · intro j hj h'
    rw [hf]
    change (testSeq N M Z j : ℂ) = 0
    rw [h.vanish j hj h',Complex.ofReal_zero]
  · intro k hk'
    rw [hval,hval];exact hmin k hk'
  intro j hj
  rw [hval,hval,div_le_iff₀ (h.pos i hi)]
  exact h.tail j hj i hi

theorem proposition_6_1_index {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ N : ℕ in atTop, ∃ A : ℕ → Finset (Finset ℤ),
      p ≤ P.real (rawUnion A N) ∧ ∀ n ∈ Icc N (2*N), ∀ S ∈ A n,
        S ⊆ win n ∧ S.Nonempty ∧ IndexTest (threshold P) N n S := by
  obtain ⟨c,C,hc,hC,hu⟩ := eligible_union ha hp
  have hr : rho P ∈ Set.Ico (0:ℝ) 1 := ⟨(Gaps.rho_pos ha hp).le,(Gaps.rho_lt ha hp).trans ha.2⟩
  obtain ⟨K,hK,H,hH,hh⟩ := prescribed_gain hr hc hC 25000
  refine ⟨exp (-4*H^2)/12,by positivity,?_⟩
  filter_upwards [hu H hH,hh,gain_ready K H hr,eventually_ge_atTop 1024] with N h1 h h0 hN
  refine ⟨family N H (rho P) c C,h1,?_⟩
  intro n hn S hS
  have hs := family_iff.mp hS
  have hN' : (1024:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hk,_,_,hm⟩ := h0
  obtain ⟨hp',hl⟩ := h n hn S hs
  have hn' := (Finset.mem_Icc.mp hn).2
  obtain ⟨Z,hz⟩ := rounded_product (by linarith : (16:ℝ) ≤ N) rfl hn' hk hK hm hs.1 hs.2.1 hp' hl
  exact ⟨hs.1,hs.2.1,index_test hN' rfl hn' hk hm hs.1 hs.2.1 hz⟩

end Mimics.Endpoint
