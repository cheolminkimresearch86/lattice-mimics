module

public import Mimics.ClippedMass
public import Mimics.UniqueCases

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}
open Pattern
variable {μ : ProbabilityMeasure Deck} {N n m k : ℕ} {I S T : Finset ℤ} {D : Finset Slot}
variable {v : ℕ → ℤ → ℝ} {χ : ℤ → ℝ} {A : ℕ → Finset (Finset ℤ)}

open scoped NNReal
variable {r : ℝ} {b : ℕ → Finset ℤ → ℝ}

variable {F : Traces}

theorem lower_bound (K : Mask a B) (hN : 2 ≤ N) (hB : 0 < B) (hp : Sampled a P)
    (hm : Mimic B (fixed ha 0 P)) (hμ : Fair μ) (ht : Tests a B N A F) :
    survival K * P.real (rawUnion A N) - 5400/(N:ℝ)^16 ≤
      ((part N A (clipped P μ K.profile A F N)).mass:ℝ) := by
  let _ := hp.1
  have hv := K.valid ha
  rw [part_mass (fun _ _ _ _ => clipped_nn hv)]
  apply le_trans (sub_le_sub (stop ha K hp hμ A N) (all_fees K hN hB hm hp.2.1 hμ ht))
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  rw [←sum_sub_distrib]
  exact sum_le_sum fun S hs => recover_fee hv hμ (means hB hm) ht hn hs

theorem common_at (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (K : Mask a B) (hμ : Fair μ)
    (G : Families) (U : ℕ → Traces)
    (ht : ∀ᶠ N in atTop, r ≤ P.real (rawUnion (G N) N) ∧ Tests a B N (G N) (U N)) :
    ∃ L : Measure Counts, survival K*r ≤ L.real Set.univ ∧
      ∀ Q, FixedClass ha B Q → L ≤ Q := by
  let _ := hp.1
  have hm := sampled_mimic hp ha hw 0
  let M (N : ℕ) := part N (G N) (clipped P μ K.profile (G N) (U N) N)
  have hs : Tendsto (fun N : ℕ => survival K*r - 5400/(N:ℝ)^16) atTop (𝓝 (survival K*r)) := by
    have h0 := ((tendsto_pow_atTop (by decide : (16:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (5400:ℝ)
    simpa only [sub_zero,Function.comp_apply] using! h0.const_sub (survival K*r)
  apply common_limit ha hB hμ (K.valid ha) G M _ hs
  · filter_upwards [eventually_ge_atTop 2,ht] with N hN h
    apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h.1 (show 0 ≤ survival K from (exp_pos _).le)) le_rfl)
    exact lower_bound K hN hB hp hm hμ h.2
  · intro Q hq
    let _ := hq.1
    filter_upwards [eventually_ge_atTop 2,ht] with N hN h
    exact part_le (fun _ hn _ hs => clipped_le K hN hB hm hq.2 hμ h.2 hn hs)
  · filter_upwards [eventually_ge_atTop 2,ht] with N hN h
    exact part_cap (Q:=P) (μ:=μ) (v:=K.profile)
      (fun _ hn _ hs => clipped_le K hN hB hm hm hμ h.2 hn hs)

theorem common (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hs : Separates a B P) :
    ∃ μ : Measure Counts, 0 < μ.real Set.univ ∧ ∀ R, FixedClass ha B R → μ ≤ R := by
  classical
  obtain ⟨r,hr,ht⟩ := hs
  obtain ⟨K⟩ := mask_exists ha hB
  obtain ⟨μ,hμ⟩ := fair_exists
  have h (N : ℕ) : ∃ A F, (∃ A F, r ≤ P.real (rawUnion A N) ∧ Tests a B N A F) →
      r ≤ P.real (rawUnion A N) ∧ Tests a B N A F := by
    by_cases h : ∃ A F, r ≤ P.real (rawUnion A N) ∧ Tests a B N A F
    · obtain ⟨A,F,hh⟩ := h
      exact ⟨A,F,fun _ => hh⟩
    · exact ⟨fun _ => ∅,fun _ _ _ => 0,fun hh => (h hh).elim⟩
  choose G U hgu using h
  obtain ⟨L,hl,hd⟩ := common_at ha hB hw hp K hμ G U (ht.mono hgu)
  exact ⟨L,(mul_pos (show 0 < survival K from exp_pos _) hr).trans_le hl,hd⟩

theorem from_separation (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hs : Separates a B P) : Conclusion ha B P :=
  (cases_iff ha hB hw hp).mpr (common_zero ha hw hp (common ha hB hw hp hs))

theorem of_prop61 (h : ∀ a B : ℝ, 0 < a → 0 < B → a*(1+B) ≤ 1 →
    ∀ P, Sampled a P → threshold P = a*B → Separates a B P) : TheoremC :=
  reduce_equality.mpr fun a B ha hB hw _ hp hs =>
    common_zero ha hw hp (common ha hB hw hp (h a B ha hB hw _ hp hs))

end Mimics.Endpoint
