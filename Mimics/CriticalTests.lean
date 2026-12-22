module

public import Mimics.CriticalBand
public import Mimics.LocalTailBound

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

theorem local_test (ha : 0 < a) (heq : (1-ρ)/2 = a*B)
    (hN : (1024:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hk : K < N)
    (hm : density N ρ ∈ Set.Icc (0:ℝ) 1) (hs : S ⊆ win n)
    (hz : RoundedProduct N n K M ρ S Z) :
    WindowTest a 0 B N (win n) S (testSeq N M Z) := by
  have hp : (16:ℝ) ≤ N := by linarith
  refine ⟨local_band ha heq hp he hz.count,hs,fun i => mul_nonneg (hz.nn _) (local_nn _ _),
    fun i hi => mul_pos (hz.pos _ hi) (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4)
      (local_low hp he hn (hs hi))),?_,?_⟩
  · intro i hi hj
    have hx := (window_abs hi).trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) K))
    rw [testSeq,hz.zero _ hx hj,zero_mul]
  intro j hj i hi
  obtain ⟨hu,ht⟩ := mask_ratio hp he hn hk hm hs hz hi hj
  exact local_combine hN he (hz.nn i) hu ht (local_low hp he hn (hs hi))

theorem deterministic (ha : 0 < a) (hρ : ρ ∈ Set.Ico (0:ℝ) 1)
    (heq : (1-ρ)/2 = a*B) : Deterministic a B ρ := by
  intro c C hc hC
  obtain ⟨K,hK,H,hH,hh⟩ := prescribed_gain hρ hc hC 25000
  refine ⟨H,hH,?_⟩
  filter_upwards [hh,gain_ready K H hρ,eventually_ge_atTop 1024] with N h h0 hN
  have hN' : (1024:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hk,_,_,hm⟩ := h0
  intro n hn S hs
  obtain ⟨hp,hl⟩ := h n hn S hs
  have hu := (Finset.mem_Icc.mp hn).2
  obtain ⟨Z,hz⟩ := rounded_product (by linarith : (16:ℝ) ≤ N) rfl hu hk hK hm hs.1 hs.2.1 hp hl
  exact ⟨_,local_test ha heq hN' rfl hu hk hm hs.1 hz⟩

theorem proposition_6_1 {P : Measure Counts} (ha : 0 < a) (hB : 0 < B)
    (hw : a*(1+B) ≤ 1) (hp : Sampled a P) (he : threshold P = a*B) :
    Separates a B P := by
  have h : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  exact separation_of_deterministic h hp
    (deterministic ha ⟨(Gaps.rho_pos h hp).le,(Gaps.rho_lt h hp).trans h.2⟩ he)

end Mimics.Endpoint
