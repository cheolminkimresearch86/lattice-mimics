import Mimics.Correspondence15
open Mimics MeasureTheory Filter Real
open scoped ENNReal

/- This file is a consumer of the compiled project, separate from the export.
   Spell out the revised hypotheses and conclusions independently of the wrappers. -/
namespace PA15Reader
open Mimics.Endpoint

theorem dyadic_input (ρ c C : ℝ) (K : ℕ)
    (hr : 0 ≤ ρ ∧ ρ < 1) (hc : 0 < c) (hC : 0 < C) (hk : 2 ≤ K) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H, H₀ ≤ H → ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, N ≤ n → n ≤ 2*N → ∀ S : Finset ℤ, S ⊆ Pattern.win n → S.Nonempty →
      ∀ b e : ℕ → ℝ,
      (∀ j < Cuts.len n, signal n S j - ρ = b j + e j) →
      (∀ j < Cuts.len n, 0 ≤ b j ∧ b j ≤ C * Cuts.profile N n H j) →
      c*H*√(N:ℝ) ≤ Cuts.mass b (n-n/2) (2*(n/2)+1) →
      (∀ side, ∀ i : ℕ, √(N:ℝ) ≤ ((2^i : ℕ):ℝ) → 4*2^i ≤ N →
         c*√((2^i : ℕ):ℝ) ≤ Cuts.mass (Cuts.face (Cuts.len n) side b) (2^i) (2^i)) →
      Cuts.ErrorBounds N (Cuts.len n) C e →
      (∀ z : ℝ, radius n K < |z| →
        0 < density N ρ + correction (radius n K) (field N n K ρ S) z) ∧
      (∀ i ∈ S, c/64 * √(K:ℝ)*log N ≤ potential (radius n K) (field N n K ρ S) i) := by
  obtain ⟨H₀,h,h'⟩ := (lemma_8_2_dyadic hr hc hC hk).2
  refine ⟨H₀,h,fun H hH => ?_⟩
  filter_upwards [h' H hH] with N hN
  intro n hn hm S hs hu b e h1 h2 h3 h4 h5
  apply hN n (Finset.mem_Icc.mpr ⟨hn,hm⟩) S
  refine ⟨hs,hu,b,e,h1,h2,h3,?_,h5⟩
  rintro side _ ⟨i,rfl⟩
  exact h4 side i

theorem all_parameters (a B : ℝ) (ha : 0<a) (hb : 0<B) (hw : a*(1+B) ≤ 1) :
    ∃ P : Measure Counts, Sampled a P ∧
      Mimic B (physical ha (uniform.prod P)) ∧
      ( (1-rho P)/2 ≤ a*B →
        (∀ θ ∈ Set.Ico (0:ℝ) 1, ∀ Q, IsProbabilityMeasure Q → Mimic B (fixed ha θ Q) → Q = P) ∧
        (∀ J, JointLaw J → Mimic B (physical ha J) → Invariant (physical ha J) → J = uniform.prod P) ∧
        (∀ ν, Phase ν → ∀ Q, IsProbabilityMeasure Q → Mimic B (physical ha (ν.prod Q)) → Q = P) ∧
        (∀ ν, Phase ν → Mimic B (physical ha (ν.prod P)) ∧
          (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform))) ∧
      ∃ J : Measure Joint, JointLaw J ∧ J.map Prod.fst = uniform ∧ J.map Prod.snd ≠ P ∧
        (∀ᵐ p ∂J, ∀ j, p.2 j ≤ 1) ∧
        (∀ j : ℤ, Integrable (fun p : Joint => (p.2 j : ℝ)) J ∧
          ∀ I : Set ℝ, MeasurableSet I → (∫ p in Prod.fst ⁻¹' I, (p.2 j:ℝ) ∂J) = uniform.real I * a) ∧
        IntensityOne (physical ha J) ∧ Mimic B (physical ha J) ∧
        physical ha J ≠ physical ha (uniform.prod P) ∧ (physical ha J).map (move a) ≠ physical ha J ∧
        ∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q := by
  obtain ⟨P,hp,_⟩ := classification_101.1 a ⟨ha,by nlinarith⟩
  obtain ⟨h0,J,⟨hj,h1,h2,_,h3,h4,h5⟩,h6,h7,h8,h9⟩ := Coupling.nonreference a B ha hb hw P hp
  exact ⟨P,hp,h0.2.2.2.2.2.2,classification_101.2.2.2 a B ha hb hw P hp,
    J,hj,h1,h9,h2,h3,h4,h5,h6,h7,h8⟩

#print axioms dyadic_input
#print axioms all_parameters
end PA15Reader
