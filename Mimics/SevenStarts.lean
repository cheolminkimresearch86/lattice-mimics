module
public import Mimics.SevenCycle
public import Mimics.CycleCut
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts Scalar Parity
set_option maxHeartbeats 1800000
variable {M : ℕ}
def WordAt (T : Finset (Fin M)) (u : ℕ) (b : Bool) :=
  hit T u = true ∧ hit T (u+1) = b ∧ hit T (u+2) = !b ∧
  hit T (u+3) = false ∧ hit T (u+4) = !b ∧ hit T (u+5) = b ∧ hit T (u+6) = true

theorem two_starts {T : Finset (Fin M)} {u : ℕ} {b : Bool} (ht : WordAt T u b) (k : ℕ) :
    start T u (k+6) = bit b ∧ start T (u+1) (k+5) = 0 ∧ start T (u+2) (k+4) = 0 ∧
    start T (u+3) (k+3) = 0 ∧ start T (u+4) (k+2) = 0 ∧ start T (u+5) (k+1) = bit b := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := ht
  have he : color (u+2) = color u := by rw [show u+2=u.succ.succ by rfl,color_succ,color_succ];simp
  have hf : color (u+4) = color u := by
    rw [show u+4=(u+2).succ.succ by rfl,color_succ,color_succ,he];simp
  have hg : color (u+1) = !color u := color_succ u
  have hi : color (u+5) = !color u := by rw [show u+5=(u+4).succ by rfl,color_succ,hf]
  have hl : color (u+6) = color u := by rw [show u+6=(u+5).succ by rfl,color_succ,hi];simp
  cases b <;>
    simp only [start_at,arc_cons,show u+1+1=u+2 by omega,show u+2+1=u+3 by omega,
      show u+3+1=u+4 by omega,show u+4+1=u+5 by omega,show u+5+1=u+6 by omega,
      h0,h1,h2,h3,h4,h5,h6,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,List.head?_cons,he,hf,hg,hi,hl] <;> cases color u <;> simp [bit,edge]

variable {ι : Type} (G : Blocks ι M)
theorem actual_word (T : Finset (Fin M)) (hc : Canon G T) (x : ι → Bool)
    (i : ι) (hi : Eligible G T i) : WordAt (turn G T x) (G.pos i) (x i) := by
  have he (k : ℕ) (hk : k < 7) :
      hit (turn G T x) (G.pos i+k) = true ↔ atB G i k ∈ turn G T x := by
    simpa [atB,Nat.mod_eq_of_lt hk] using hit_fin (turn G T x) (atB G i k)
  have h1 := hc i hi
  have h2 : right G i ∈ T := by by_contra hn;exact h1 (hi.2.2.2.1.mpr hn)
  have h4 : atB G i 4 ∈ T := by by_contra hn;exact h1 (hi.2.2.2.2.1.mpr hn)
  have h5 : atB G i 5 ∉ T := fun h => h1 (hi.2.2.2.2.2.mpr h)
  unfold left at h1
  unfold right at h2
  unfold WordAt
  refine ⟨?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,
    Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,?_⟩
  · exact (he 0 (by decide)).mpr (by simp [turn_at,tog_at,hi.1])
  all_goals cases hh : x i <;> simp [he 1 (by decide),he 2 (by decide),
    he 3 (by decide),he 4 (by decide),he 5 (by decide),he 6 (by decide),turn_at,tog_at,hh,
    h1,h2,hi.2.1,h4,h5,hi.2.2.1]

end Mimics.Seven
