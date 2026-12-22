module

public import Mimics.CellPrimitive

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {N n m D K j l k : ℕ} {S : Finset ℤ} {H ρ c C : ℝ}

open Scalar
variable {L i r : ℕ} {U : Finset (Fin (L+1))}

theorem lead_guard (he : Scalar.hit U L = true) (hL : (L+1)%2 = 0) (hl : 2 ≤ lead U) (hi : i < lead U) :
    inner U i = 1 + if i = 0 then (lead U)%2 else 0 := by
  have hz : Scalar.hit U i = false :=
    Bool.eq_false_iff.mpr fun h => hi.not_ge ((lead_spec he).2.2 i (hi.trans_le (lead_spec he).2.1).le h)
  by_cases h : i+1 = lead U
  · simp [inner,h,show i ≠ 0 by omega]
  · have hx : Scalar.hit U (i+1) = false :=
      Bool.eq_false_iff.mpr fun hx => h
        (le_antisymm hi ((lead_spec he).2.2 _ (hi.trans_le (lead_spec he).2.1) hx))
    by_cases hi' : i = 0
    · subst i
      have hy := inner_targets he hl hL (lead_spec he).2.1 (lead_spec he).1
      rw [tally_end,zero_add,inner_zero he hl (lead_spec he).2.1 (lead_spec he).1,add_zero] at hy
      have hm : Scalar.tally (inner U) 0 (lead U) = inner U 0 + (lead U-1) := by
        conv_lhs => rw [show lead U = lead U-1+1 by omega]
        rw [tally_tail]
        have heq (j) (hj : j ∈ range (lead U-1)) : inner U (0+1+j) = 1 := by
          rw [mem_range] at hj
          have hf (l : ℕ) (h : l < lead U) : Scalar.hit U l = false :=
            Bool.eq_false_iff.mpr fun h' => h.not_ge ((lead_spec he).2.2 _
              (h.trans_le (lead_spec he).2.1).le h')
          by_cases ht : 0+1+j+1=lead U
          · simp [inner,ht]
          · simp [inner,mult,hf (0+1+j) (by omega),ht,extra,hf (0+1+j+1) (by omega)]
        rw [Scalar.tally,sum_congr rfl heq,sum_const,card_range,smul_eq_mul,mul_one]
      have hp := inner_positive hz
      have hu := inner_cap U 0
      rw [ite_eq_left rfl]
      omega
    · simp [inner,mult,hz,hi',h,extra,hx]

theorem inner_primitive (hs : S ⊆ win n) (ht : S.Nonempty) (hk : 2 ≤ K)
    (hN : 1 ≤ N) (hn : n ≤ 2*N) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) {x y : ℝ}
    (hx : |x| ≤ radius n K) (hy : |y| ≤ radius n K) :
    |∫ t in x..y, cells n K (residual N n K ρ S) t| ≤ 22+12*(K:ℝ) := by
  exact (cell_bound (residual_bound hm hρ n K S)
    (fun _ => residual_prefix hs ht hk hN hn hm hρ) hx hy).trans_eq (by ring)

theorem inner_data (h : Cuts.Large N n H) (hk : 2 ≤ K) (hc : 0 < C)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hm : density N ρ ∈ Set.Icc (0:ℝ) 1)
    (hel : Eligible N n H ρ c C S) :
    (rootsInside n K S).length%2 = 0 ∧
    (∀ j < Cuts.len (n+K), inner (augmented n K S) j = 0 ↔ (j:ℤ)-(n+K:ℕ) ∈ S) ∧
    (∀ x, |cells n K (surplus N n K ρ S) x| ≤ 2) ∧
    (∀ x y, |x| ≤ radius n K → |y| ≤ radius n K →
      |∫ t in x..y, cells n K (residual N n K ρ S) t| ≤ 22+12*(K:ℝ)) ∧
    ∃ b e : ℕ → ℝ,
      (∀ j < Cuts.len n, signal n S j - ρ = b j + e j) ∧
      (∀ j < Cuts.len n, 0 ≤ b j ∧ b j ≤ C*Cuts.profile N n H j) ∧
      c*H*√(N:ℝ) ≤ Cuts.mass b (n-n/2) (2*(n/2)+1) ∧
      (∀ side, ∀ r : ℕ, √(N:ℝ) ≤ r → 4*r ≤ N →
        c*√(r:ℝ) ≤ Cuts.mass (Cuts.face (Cuts.len n) side b) r r) ∧
      Cuts.ErrorBounds N (Cuts.len n) C e ∧
      (∀ x, cells n K (surplus N n K ρ S) x = cells n K (extend n K b) x +
        cells n K (extend n K e) x + cells n K (residual N n K ρ S) x) ∧
      (∀ x, |cells n K (extend n K b) x| ≤ 2*C ∧
        |cells n K (extend n K e) x| ≤ 1+2*C ∧ |cells n K (residual N n K ρ S) x| ≤ 3) := by
  obtain ⟨hs,ht,_,b,e,hd,hb,hc1,hr,he⟩ := hel
  have hN : 1 ≤ N := by
    have h1 := h.room
    by_contra! h0
    rw [show N = 0 by omega,Nat.cast_zero,sqrt_zero] at h1
    linarith [h.pos]
  refine ⟨roots_even hs ht hk,fun _ => inner_site hs ht hk,fun _ => surplus_bound hm _ _ _ _,
    fun _ _ => inner_primitive hs ht hk hN h.upper hm hρ,
    b,e,hd,hb,hc1,hr,he,fun _ => discrete_split hd N K _,fun x => ?_⟩
  have hx := component_caps h hc hρ hd hb ⌊x+radius n K⌋₊ K
  exact ⟨hx.1,hx.2,residual_bound hm hρ _ _ _ _⟩

end Mimics.Endpoint
