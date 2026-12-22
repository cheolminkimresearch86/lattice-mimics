module

public import Mimics.FreeCenters
public import Mimics.CutFluctuation

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Scalar Parity
variable {M : ℕ}
def start (T : Finset (Fin M)) (u n : ℕ) : ℝ :=
  Quad.edges T u (n+1) - Quad.edges T (u+1) n
theorem start_at (T : Finset (Fin M)) (u n : ℕ) :
    start T u n = if hit T u then (edge (some (color u)) (arc T (u+1) n).head? : ℝ) else 0 := by
  rw [start,Quad.edges,Quad.edges,arc_cons]
  split
  · cases arc T (u+1) n <;> simp [line,steps_cons,steps_nil,edge]
  · simp

def WordAt (T : Finset (Fin M)) (u : ℕ) (b : Bool) :=
  hit T u = true ∧ hit T (u+1) = b ∧ hit T (u+2) = !b ∧
  hit T (u+3) = false ∧ hit T (u+4) = true

theorem two_starts {T : Finset (Fin M)} {u : ℕ} {b : Bool} (ht : WordAt T u b) (k : ℕ) :
    start T u (k+4) = bit b ∧ start T (u+1) (k+3) = bit b ∧ start T (u+2) (k+2) = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := ht
  have he : color (u+2) = color u := by rw [show u+2=u.succ.succ by rfl,color_succ,color_succ];simp
  have hf : color (u+4) = color u := by
    rw [show u+4=(u+2).succ.succ by rfl,color_succ,color_succ,he];simp
  have hg : color (u+1) = !color u := color_succ u
  cases b <;>
    simp only [start_at,arc_cons,show u+1+1=u+2 by omega,show u+2+1=u+3 by omega,
      show u+3+1=u+4 by omega,h0,h1,h2,h3,h4,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,List.head?_cons,he,hf,hg] <;> cases color u <;> simp [bit,edge]

variable {T U : Finset (Fin M)}
def Patch (T U : Finset (Fin M)) (a D : ℕ) (d : ℕ → ℝ) :=
  ∀ k, k < M → hit T k ≠ hit U k → ∃ u, WordAt T u false ∧ WordAt U u true ∧
    (k=u+1 ∨ k=u+2) ∧ d u = 1 ∧ d (u+1) = 1 ∧ u+4 < a+D

theorem heads {d : ℕ → ℝ} {b D : ℕ} (h : Patch T U b D d) (a n : ℕ) (hnm : a+n ≤ M)
    (ha : hit T a = hit U a) :
    (arc T a n).head? = (arc U a n).head? := by
  induction n generalizing a with
  | zero => simp [arc_nil]
  | succ n ih =>
    rw [arc_cons,arc_cons,ha]
    split
    · rfl
    next hh =>
      by_cases hn0 : n = 0
      · simp [hn0,arc_nil]
      apply ih (a+1) (by omega)
      by_contra hn
      obtain ⟨u,ht,hu,hk,_⟩ := h (a+1) (by omega) hn
      rcases hk with hk|hk
      · have he : a=u := by omega
        exact hh (he.symm ▸ hu.1)
      · have he : a=u+1 := by omega
        rw [he,hu.2.1] at hh;contradiction


end Mimics.Cuts
