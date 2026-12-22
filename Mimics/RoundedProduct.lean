module

public import Mimics.LogComparison
public import Mimics.ProductLogs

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

open Mimics.Quad Mimics.Cycle

structure RoundedProduct (N n K M : ℕ) (ρ : ℝ) (S : Finset ℤ) (Z : List ℝ) : Prop where
  count : |(Z.length:ℝ)-density N ρ * M| ≤ 5
  even : Z.length%2 = 0
  periodic : Function.Periodic (mask M Z) (M:ℝ)
  nn : ∀ i : ℤ, 0 ≤ mask M Z i
  zero : ∀ i : ℤ, |(i:ℝ)| ≤ (n:ℝ)+K → i ∉ S → mask M Z i = 0
  pos : ∀ i ∈ S, 0 < mask M Z i
  low : ∀ i ∈ S, 12616*log N ≤
    log |mask M Z i| + Z.length * log (M/π) - density N ρ * meanLog N M
  high : ∀ j : ℤ, |(j:ℝ)| ≤ M/2 → mask M Z j ≠ 0 →
    log |mask M Z j| + Z.length * log (M/π) - density N ρ * meanLog N M ≤
      potential (radius n K) (field N n K ρ S) j + 12384*log N

theorem rounded_product (hN : (16:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N)
    (hk : K < N) (hK : 2 ≤ K) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hs : S ⊆ win n) (ht : S.Nonempty) (hp : ExteriorPos N n K ρ S)
    (hl : ∀ i ∈ S, 25000*log N ≤ potential (radius n K) (field N n K ρ S) i) :
    ∃ Z, RoundedProduct N n K M ρ S Z := by
  have hM : 0 < M := by rw [he];exact pow_pos (by omega) _
  have hR : radius n K < M/2 := by
    obtain ⟨hw,hu⟩ := wide_period hN he
    linarith [radius_le hn hk]
  obtain ⟨Y,Z,hy,hz⟩ := round_period hm hp hR
  have hnn := lattice_sign hs ht hK hM hR Y Z
  have hc (i : ℤ) (hi : i ∈ S) := exact_mask (Z:=completeRoots n K S Y Z) (x:=i)
    hN hM (fun _ => selected_distance hs ht hK hy hR hi)
  refine ⟨_,mass_cap hN he hn hk hm hz,total_even hs ht hK Y Z,root_period hs ht hK hM Y Z,
    hnn,fun _ hi hj => core_zero hs ht hK hi hj M Y Z,
    fun i hi => lt_of_le_of_ne (hnn i) (hc i hi).1.symm,?_,?_⟩
  · intro i hi
    have hi' : |(i:ℝ)| ≤ M/2 := by
      have ha := window_abs (hs hi)
      unfold radius at hR
      linarith [Nat.cast_nonneg (α:=ℝ) K]
    rw [(hc i hi).2]
    linarith [(abs_le.mp (compare_eval hN he hn hk hm hz hi')).1,hl i hi]
  intro j hj hx
  linarith [upper_mask hM hx N,(abs_le.mp (compare_eval hN he hn hk hm hz hj)).2]

theorem mask_ratio {j : ℤ} (hN : (16:ℝ) ≤ N) (he : M=N^7)
    (hn : n ≤ 2*N) (hk : K < N) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hs : S ⊆ win n) (hz : RoundedProduct N n K M ρ S Z) (hi : i ∈ S) (hj : j ∉ win n) :
    mask M Z j ≤ exp (24*N) * mask M Z i ∧
    (|(j:ℝ)| ≤ M/2 → mask M Z j ≤ exp (-232*log N) * mask M Z i) := by
  have hM : 0 < M := by rw [he];exact pow_pos (by omega) _
  have hl := hz.low i hi
  have hp := hz.pos i hi
  have h0 := large_log hN
  by_cases h : mask M Z j = 0
  · rw [h];exact ⟨by positivity,fun _ => by positivity⟩
  have h1 := lt_of_le_of_ne (hz.nn j) (Ne.symm h)
  have h2 (t : ℝ) (hu : log |mask M Z j|-log |mask M Z i| ≤ t) :
      mask M Z j ≤ exp t * mask M Z i := by
    rw [abs_of_pos h1,abs_of_pos hp] at hu
    rw [←div_le_iff₀ hp,←log_le_iff_le_exp (by positivity),log_div h1.ne' hp.ne']
    exact hu
  constructor
  · obtain ⟨u,hu,hv⟩ := move_to_period hM hz.periodic j
    have hh := hz.high u hu (by rwa [hv])
    rw [hv] at hh
    apply h2
    linarith [cap_potential hn hk hm u S]
  intro ha
  have hb : radius n K < |(j:ℝ)| := by
    rcases exterior_cases j n K with hh|hh
    · exact (h (hz.zero j hh (fun hj' => hj (hs hj')))).elim
    linarith
  have hh := hz.high j ha h
  rw [outside_zero (field_bdd hm n K S) hb] at hh
  apply h2
  linarith

end Mimics.Endpoint
