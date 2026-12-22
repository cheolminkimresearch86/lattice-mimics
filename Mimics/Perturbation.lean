module

public import Mimics.RayControl
public import Mimics.QuadFinite

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


open Filter Topology MeasureTheory Labels
variable {a β A B p r δ : ℝ} {P : Measure Counts}

def epsilon (a A γ : ℝ) := amount (268920*A) ((π/a)^2) γ

theorem epsilon_pos (ha : 0 < a) (A γ : ℝ) : 0 < epsilon a A γ :=
  amount_pos _ (by positivity) _

theorem perturbation {H : ℕ} (ha : 0 < a) (hL : 0 < t+s) (ht : t+s ≤ M)
    (hl : a/2 ≤ ((t+s:ℕ):ℝ)/M) (he : M%2=0) (hg : 0 < γ) (hA : 2 ≤ A)
    (h : ((H+s-1:ℕ):ℝ) < (M:ℝ)/2 - β * M/2 - 5*γ*M) :
    ∃ V : (Fin t → Fin M) → Fin M → ℝ, (∀ x, Rule H s x (V x)) ∧
      2*epsilon a A γ * energyAt M t s β A ≤ meanPairs s V :=
  physical_rule ha hL hl he hg (by linarith : 0 ≤ 268920*A) h
    (fun T _ => log_control hA he (by omega) T)

def CircleData (M t s H : ℕ) (β A δ ε : ℝ) : Prop :=
  0 < M ∧ 0 < s ∧ t+s ≤ M ∧ M%2=0 ∧ t+s-1+H < M ∧
  avg M (t+s) t (fun T => ((T \ centers (t+s) t β A T).card:ℝ)) ≤ δ*M ∧
  ∃ V : (Fin t → Fin M) → Fin M → ℝ, (∀ x, Rule H s x (V x)) ∧
    2*ε * energyAt M t s β A ≤ meanPairs s V

theorem sequence_data (ha : a ∈ Set.Ioo (0:ℝ) 1) (h : Reserved a B p β γ r)
    (hd : 0 < δ) : ∃ A ε, 2 ≤ A ∧ 0 < ε ∧ ∀ᶠ i : ℕ in atTop,
      CircleData (size a (i+1)) (kept p (i+1)) ((i+1)-kept p (i+1)) (band B (i+1))
        β A δ ε := by
  obtain ⟨A,hA,hu⟩ := good_reserved ha h hd
  refine ⟨A,epsilon a A γ,hA,epsilon_pos ha.1 _ _,?_⟩
  have hs := scheme ha h.1
  filter_upwards [hu, hs.lr.eventually (le_mem_nhds (show a/2 < a by linarith [ha.1]))]
    with i hi hr
  have hp := Nat.succ_pos i
  have hk := kept_lt h.1 hp
  have he := Nat.add_sub_of_le hk.le
  obtain ⟨h1,h2⟩ := h.2.2.2.2.2 (i+1) hp
  have hc := hs.col i
  refine ⟨hs.pos i, Nat.sub_pos_of_lt hk,by rw [he]; exact hc,size_even _ _,by rw [he];exact h1,
    by rw [he];exact hi,?_⟩
  exact perturbation ha.1 (by rw [he];exact hp) (by rw [he];exact hc) (by rw [he];exact hr)
    (size_even _ _) h.2.1 hA h2

theorem finite_construction (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ p β γ r, Reserved a B p β γ r ∧
      ∀ δ : ℝ, 0 < δ → ∃ A ε, 2 ≤ A ∧ 0 < ε ∧ ∀ᶠ i : ℕ in atTop,
      CircleData (size a (i+1)) (kept p (i+1)) ((i+1)-kept p (i+1)) (band B (i+1))
        β A δ ε := by
  obtain ⟨_,_,p,β,γ,r,hr⟩ := reserve ha ha' hb hp h
  exact ⟨p,β,γ,r,hr,fun _ hd => sequence_data ⟨ha,ha'⟩ hr hd⟩

end Mimics.Quad
