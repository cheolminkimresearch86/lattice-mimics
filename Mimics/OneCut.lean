module

public import Mimics.CutTails

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {α : Type} [Fintype α] {v : α → ℝ} {N M L n : ℕ} {p c H ρ : ℝ}
def Decomp (N n : ℕ) (H ρ c C : ℝ) (F : ℕ → ℝ) :=
  ∃ b e, Gain N n H c b ∧ ErrorBounds N (len n) C e ∧
    ∀ j, j < len n → F j - ρ = b j + e j
def Admits (N : ℕ) (H ρ c C : ℝ) (T : Finset (Fin M)) :=
  ∃ n, N ≤ n ∧ n ≤ 2*N ∧ Decomp N n H ρ c C (A (first N n) (len n) T)

theorem on_support (hv : Law v) (R S F : α → Prop)
    (hr : Pr v (fun x => ¬ R x) ≤ 1/4) (hs : Pr v (fun x => ¬ S x) ≤ 1/16)
    (hf : ∀ x, v x ≠ 0 → R x → S x → F x) :
    1/2 ≤ Pr v F := by
  have h1 : 1 ≤ Pr v (fun x => ¬ R x) + Pr v (fun x => ¬ S x) + Pr v F := by
    apply le_trans hv.norm.ge
    unfold Pr E
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : v x = 0
    · simp [hx]
    have h := hv.nn x
    have := hf x hx
    by_cases hR : R x
    · by_cases hS : S x
      · simp [hR,hS,this hR hS]
      · simp [hR,hS];split <;> simp [h]
    · simp [hR];split_ifs <;> simp <;> linarith
  linarith
theorem one_cut (h : Size N M) (hl : L ≤ M) (he : M%2 = 0) (hn : Large N n H)
    (hb : |rate M L-ρ| * N ≤ 1) (hp : 0 < p)
    (hd : Pr (distAt h hl n H p) (fun x => ¬ Gain N n H c (signal h hl n H p x.1)) ≤ 1/4) :
    1/2 ≤ Pr (distAt h hl n H p) (fun x =>
      Admits N H ρ c 10000 (new (exposure h hl) x)) := by
  apply on_support (tilts h hl n H p hn) _ _ _ hd (simultaneous (fluct_law h hl he hn hb p))
  intro x hx hr hs
  exact ⟨n,hn.lower,hn.upper,signal h hl n H p x.1,errorAt h hl n H p ρ x,hr,hs,
    tilted_change h hl n H p hp hn x hx ρ⟩

end Mimics.Cuts
