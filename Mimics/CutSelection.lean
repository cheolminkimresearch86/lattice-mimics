module

public import Mimics.NonemptyCut

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Filter MeasureTheory
variable {N n : ℕ} {a H ρ c C : ℝ} {P : Measure Counts} {X : Counts}
/-- Local indices 0 through 2n correspond to the integer sites from -n through n.
Even the ring requirement is imposed at every integer radius in range. -/
def Satisfies (N n : ℕ) (H ρ c C : ℝ) (F : ℕ → ℝ) :=
  (∃ j, j < len n ∧ F j = 1) ∧
  ∃ b e : ℕ → ℝ,
    (∀ j, j < len n → F j - ρ = b j + e j) ∧
    (∀ j, j < len n → 0 ≤ b j ∧ b j ≤ C * profile N n H j) ∧
    c*H*√(N:ℝ) ≤ mass b (n-n/2) (2*(n/2)+1) ∧
    (∀ side, ∀ r : ℕ, √(N:ℝ) ≤ r → 4*r ≤ N →
      c*√(r:ℝ) ≤ mass (face (len n) side b) r r) ∧
    ErrorBounds N (len n) C e
def Selection (N : ℕ) (H ρ c C : ℝ) (X : Counts) :=
  ∃ n, N ≤ n ∧ n ≤ 2*N ∧ Satisfies N n H ρ c C (fun j => ind (OddPair n X j))
theorem satisfies_congr {f g : ℕ → ℝ} (he : ∀ j, j < len n → f j = g j) :
    Satisfies N n H ρ c C f → Satisfies N n H ρ c C g := by
  rintro ⟨⟨j,hj,hj'⟩,b,e,hd,hb,hm,hr,hf⟩
  exact ⟨⟨j,hj,(he j hj).symm.trans hj'⟩,b,e,fun i hi => by rw [← he i hi];exact hd i hi,
    hb,hm,hr,hf⟩
theorem selection_meas :
    MeasurableSet {Y | Selection N H ρ c C Y} := by
  let E := fun n => {Y | Satisfies N n H ρ c C (A 0 (len n) (window n Y))}
  have he (n : ℕ) : MeasurableSet (E n) :=
    (translateIndices (-(n:ℤ))).measurable
      (obs_meas (Gaps.sites (len n)) (fun T => Satisfies N n H ρ c C (A 0 (len n) T)))
  have hu : {Y | Selection N H ρ c C Y} = ⋃ n ∈ Icc N (2*N), E n := by
    ext Y
    simp only [Set.mem_ofPred_eq,Selection,Set.mem_iUnion,mem_Icc]
    have hh (n j : ℕ) (hj : j<len n) :
        A 0 (len n) (window n Y) j = ind (OddPair n Y j) :=
      (window_start Y hj).trans (odd_indicator Y hj)
    exact ⟨fun ⟨n,h1,h2,h3⟩ => ⟨n,⟨h1,h2⟩,satisfies_congr (fun j hj => (hh n j hj).symm) h3⟩,
      fun ⟨n,⟨h1,h2⟩,h3⟩ => ⟨n,h1,h2,satisfies_congr (hh n) h3⟩⟩
  rw [hu];exact Finset.measurableSet_biUnion _ (fun i _ => he i)

theorem realize_cut (hn : N ≤ n) (h : Decomp N n H ρ c 10000 (oddStart n X))
    (hx : ∃ j, j < len n ∧ OddPair n X j) :
    Satisfies N n H ρ c 10000 (fun j => ind (OddPair n X j)) := by
  obtain ⟨j,hj,hx⟩ := hx
  obtain ⟨b,e,hb,he,hd⟩ := h
  refine ⟨⟨j,hj,by simp [ind,hx]⟩,b,e,?_,?_,center_mass hb,?_,he⟩
  · intro i hi;dsimp only;rw [← odd_indicator X hi];exact hd i hi
  · intro i _
    have hi := hb.1 i
    exact ⟨hi.1,by linarith [hi.2,hi.1]⟩
  · intro side r hr hu;exact ring_mass hb hn hr hu side

theorem lemma_7_1 (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real {X | Selection N H (rho P) c C X} := by
  obtain ⟨c,hc,h⟩ := chosen_many ha hp
  refine ⟨c,10000,hc,by norm_num,?_⟩
  intro H hH
  filter_upwards [h H hH,eventually_pair (Gaps.rho_pos ha hp)] with N hN hP
  have := hp.1
  apply hN.trans
  refine measureReal_mono ?_
  rintro X ⟨n,hn,hu,hd⟩
  exact ⟨n,hn,hu,realize_cut hn hd (hP _ hn hu _ _ X hd)⟩

/-- Constants are uniform over all representations of the reference law at a fixed a. -/
theorem cut_constants {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ P : Measure Counts, Sampled a P →
      ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real {X | Selection N H (rho P) c C X} := by
  obtain ⟨P,hp,_⟩ := reference a ha
  obtain ⟨c,C,hc,hC,h⟩ := lemma_7_1 ha hp
  refine ⟨c,C,hc,hC,?_⟩
  intro Q hq
  rw [Binary.sampled_unique hq hp]
  exact h

end Mimics.Cuts
