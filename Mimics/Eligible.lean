module

public import Mimics.CommonMeasure
public import Mimics.CutSelection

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

def signal (n : ℕ) (S : Finset ℤ) := Cuts.A 0 (Cuts.len n) (strip n (Cuts.len n) S)

def Eligible (N n : ℕ) (H ρ c C : ℝ) (S : Finset ℤ) :=
  S ⊆ win n ∧ S.Nonempty ∧ Cuts.Satisfies N n H ρ c C (signal n S)

open scoped Classical in
def family (N : ℕ) (H ρ c C : ℝ) (n : ℕ) :=
  (win n).powerset.filter (Eligible N n H ρ c C)

theorem family_iff : S ∈ family N H ρ c C n ↔ Eligible N n H ρ c C S := by
  classical
  rw [family,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem strip_snapshot (X : Counts) (n : ℕ) :
    strip n (Cuts.len n) (snapshot n X) = Cuts.window n X := by
  ext i
  have hi := i.isLt
  unfold Cuts.len at hi
  have hw : (i.val:ℤ)-n ∈ win n := mem_win.mpr (by omega)
  rw [← Scalar.hit_fin (Cuts.window n X) i,Cuts.window_hit X i.isLt]
  simp [strip,snapshot,hw]

theorem signal_snapshot (X : Counts) (hj : j < Cuts.len n) :
    signal n (snapshot n X) j = Cuts.ind (Cuts.OddPair n X j) := by
  rw [signal,strip_snapshot,Cuts.window_start X hj,Cuts.odd_indicator X hj]

theorem event_cover : {X | Cuts.Selection N H ρ c C X} ⊆ rawUnion (family N H ρ c C) N := by
  rintro X ⟨n,hn,hu,h⟩
  refine ⟨n,mem_Icc.mpr ⟨hn,hu⟩,family_iff.mpr ⟨filter_subset _ _,?_,
    Cuts.satisfies_congr (fun _ hj => (signal_snapshot X hj).symm) h⟩⟩
  obtain ⟨j,hj,he⟩ := h.1
  have hm : Cuts.OddPair n X j := by
    by_contra hh
    simp [Cuts.ind,hh] at he
  unfold Cuts.len at hj
  exact ⟨_,mem_filter.mpr ⟨mem_win.mpr (by omega),hm.1⟩⟩

theorem eligible_union (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N in atTop,
      exp (-4*H^2)/12 ≤ P.real (rawUnion (family N H (rho P) c C) N) := by
  let _ := hp.1
  obtain ⟨c,C,hc,hC,h⟩ := Cuts.lemma_7_1 ha hp
  exact ⟨c,C,hc,hC,fun H hH => (h H hH).mono fun _ hN =>
    hN.trans (measureReal_mono event_cover)⟩

def Deterministic (a B ρ : ℝ) :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ n ∈ Icc N (2*N), ∀ S : Finset ℤ, Eligible N n H ρ c C S →
      ∃ F, WindowTest a 0 B N (win n) S F

theorem separation_of_deterministic (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (h : Deterministic a B (rho P)) : Separates a B P := by
  classical
  obtain ⟨c,C,hc,hC,hp⟩ := eligible_union ha hp
  obtain ⟨H,hH,h⟩ := h c C hc hC
  refine ⟨exp (-4*H^2)/12,by positivity,?_⟩
  filter_upwards [hp H hH,h] with N hN h
  choose! F hF using h
  exact ⟨family N H (rho P) c C,F,hN,fun n hn S hs =>
    ⟨(family_iff.mp hs).2.1,hF n hn S (family_iff.mp hs)⟩⟩

theorem of_deterministic (h : ∀ a B ρ : ℝ, 0 < a → 0 < B → a*(1+B) ≤ 1 →
    0 < ρ → ρ < a → (1-ρ)/2 = a*B → Deterministic a B ρ) : TheoremC := by
  apply of_prop61
  intro a B ha hB hw P hp ht
  have h1 : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,by nlinarith⟩
  exact separation_of_deterministic h1 hp
    (h a B _ ha hB hw (Gaps.rho_pos h1 hp) (Gaps.rho_lt h1 hp) ht)

end Mimics.Endpoint
