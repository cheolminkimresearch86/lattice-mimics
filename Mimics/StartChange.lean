module

public import Mimics.FirstStart

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Scalar Parity
variable {M a D : ℕ} {T U : Finset (Fin M)}
theorem point_change {d : ℕ → ℝ} (h : Patch T U a D d) (hm : a+D ≤ M)
    (hi : ∀ u, d u ≠ 0 → d u = 1 ∧ ∃ v, WordAt T v false ∧ WordAt U v true ∧
      v+4 < a+D ∧ (u=v ∨ u=v+1)) (j : ℕ) (hj : j<D) :
    A a D U j - A a D T j = d (a+j) := by
  let z := a+j
  have he (S : Finset (Fin M)) : A a D S j = start S z (D-(j+1)) := by
    rw [A,start,show D-(j+1)+1=D-j by omega,show z+1=a+(j+1) by unfold z;omega]
  rw [he,he]
  have hz : z = a+j := rfl
  change _ = d z
  by_cases hd : d z = 0
  · rw [hd]
    by_cases ht : hit T z = hit U z
    · rw [start_at,start_at,ht]
      by_cases heq : j+1 = D
      · simp [heq,arc_nil]
      have ha : hit T (z+1) = hit U (z+1) := by
        by_contra hn
        obtain ⟨v,_,_,hk,h1,h2,_⟩ := h _ (by omega) hn
        rcases hk with hk|hk
        · rw [show z=v by omega,h1] at hd;norm_num at hd
        · rw [show z=v+1 by omega,h2] at hd;norm_num at hd
      rw [heads h _ _ (by omega) ha,sub_self]
    obtain ⟨v,h1,h2,hk,_,heq,hb⟩ := h z (by omega) ht
    rcases hk with hk|hk
    · rw [hk,heq] at hd; norm_num at hd
    · rw [hk,show D-(j+1)=(D-j-3)+2 by omega,(two_starts h1 _).2.2,(two_starts h2 _).2.2,sub_self]
  · obtain ⟨heq,v,ht,hu,hv,hk⟩ := hi z hd
    rw [heq]
    rcases hk with hk|hk
    · rw [hk,show D-(j+1)=(D-j-5)+4 by omega,(two_starts ht _).1,(two_starts hu _).1];simp [bit]
    · rw [hk,show D-(j+1)=(D-j-4)+3 by omega,(two_starts ht _).2.1,(two_starts hu _).2.1];simp [bit]

variable {ι : Type} (G : Blocks ι M)
theorem actual_word (T : Finset (Fin M)) (hc : Canon G T) (x : ι → Bool)
    (i : ι) (hi : Eligible G T i) : WordAt (turn G T x) (G.pos i) (x i) := by
  have he (k : ℕ) (hk : k < 5) :
      hit (turn G T x) (G.pos i+k) = true ↔ atB G i k ∈ turn G T x := by
    simpa [atB,Nat.mod_eq_of_lt hk] using hit_fin (turn G T x) (atB G i k)
  have h1 := hc i hi
  have h2 : right G i ∈ T := by by_contra hn;exact h1 (hi.2.2.2.mpr hn)
  have h0 := (he 0 (by decide)).mpr (by simp [turn_at,tog_at,hi.1])
  have h3 := (he 3 (by decide)).not.mpr (by simp [turn_at,tog_at,hi.2.1])
  have h4 := (he 4 (by decide)).mpr (by simp [turn_at,tog_at,hi.2.2.1])
  refine ⟨h0,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,by simpa using h3,h4⟩
  · rw [he 1 (by decide)]
    change left G i ∈ _ ↔ _
    simp [left_at,h1]
  · rw [he 2 (by decide)]
    change right G i ∈ _ ↔ _
    simp [right_at,h2]

end Mimics.Cuts
