module
public import Revision.Odds
public import Mimics.CenteredStock

@[expose] public section
noncomputable section
open Finset Real Filter MeasureTheory Mimics.Cycle
open scoped Classical
namespace Mimics.Cuts
variable {N M L : ℕ}
def freeNumber {ι : Type} (I : Finset ι) (F : ι → Prop) : ℝ :=
  (I.filter F).card

theorem supply_le_free {ι : Type} (I : Finset ι) (p : ι → ℝ)
    (F : ι → Prop) {d : ℝ} (h : ∀ i, usable d (p i) → F i) :
    supply I d p ≤ freeNumber I F := by
  have he : freeNumber I F = ∑ i ∈ I, ind (F i) := by
    rw [freeNumber,← sum_boole]
    simp [ind]
  rw [he,supply]
  apply sum_le_sum
  intro i _
  by_cases hu : usable d (p i)
  · simp [ind,hu,h i hu]
  · simpa [ind,hu] using ind_nn (F i)

def free4 (h : Size N M) (z : Scene M (Cand N)) (i : Cand N) :=
  Eligible (grid h) z.1 i ∧ ¬incident z.2 i

theorem centered_free_tail {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ᶠ m in atTop,
      ∀ N, ∀ h : Size N (period m), ∀ hn : 130 ≤ N,
      ∀ r l : ℕ, 4096 ≤ l → r+l ≤ 4*N+1 →
      Pr (exposure (trim_size h hn) (modes_lt ha m).le).w
        (fun z => freeNumber (centeredSlot N r l) (free4 (trim_size h hn) z) < c*l) ≤
          5*exp (-k*l) := by
  obtain ⟨p,c,k,hp',hc,hk,hs⟩ := lemma_7_2_centered ha hp
  refine ⟨c,k,hc,hk,?_⟩
  filter_upwards [hs] with m hm N h hn r l hl hr
  refine le_trans ?_ (hm N h hn r l hl hr)
  apply monoPr (exposure _ _).hw
  intro z hz
  refine lt_of_le_of_lt (supply_le_free _ _ _ ?_) hz
  intro i hi
  exact (usable_free (trim_size h hn) (modes_lt ha m).le z i hp' hi).imp_right And.left
end Mimics.Cuts

namespace Mimics.Seven
open Cuts
variable {N M L : ℕ}

def free7 (h : Size N M) (z : Scene M (Cand N)) (i : Cand N) :=
  Eligible (grid h) z.1.1 i ∧ ¬incident z.2 i

theorem probability_at_free (h : Size N M) (hl : L ≤ M) (z : Scene M (Cand N))
    (hc : Canon (grid h) z.1.1) (i : Cand N) (hf : free7 h z i) :
    (exposure h hl).p z i ∈ Set.Icc (1/65:ℝ) (1/2) := by
  have hu := usable_at (grid h) (grid_sparse h) z hc i hf.1 hf.2
  rw [(usable_free h hl z i reserve_pos hu).2.2]
  exact free_probability _ i (grid_sparse h) _ hc hf.1

theorem balanced_free_tail {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : Sampled a P) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ᶠ m in atTop,
      ∀ N, ∀ h : Size N (period m),
      ∀ r l : ℕ, 2048 ≤ l → r+l ≤ 4*N+1 →
      Pr (exposure h (modes_lt ha m).le).w
        (fun z => freeNumber (slot h r l) (free7 h z) < c*l) ≤ 5*exp (-k*l) := by
  obtain ⟨p,c,k,hp',hc,hk,hs⟩ := lemma_7_2 ha hp
  refine ⟨c,k,hc,hk,?_⟩
  filter_upwards [hs] with m hm N h r l hl hr
  refine le_trans ?_ (hm N h r l hl hr)
  apply monoPr (exposure _ _).hw
  intro z hz
  refine lt_of_le_of_lt (supply_le_free _ _ _ ?_) hz
  intro i hi
  exact (usable_free h (modes_lt ha m).le z i hp' hi).imp_right And.left
end Mimics.Seven
