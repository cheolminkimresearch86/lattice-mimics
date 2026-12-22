module

public import Mimics.CutRate

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Scalar Mimics.Parity Mimics.Cover
variable {M L n N a b D : ℕ} {H ρ c C : ℝ}
theorem edges_match (hm : 0<M) (hl : 0<L) {T : Finset (Fin M)} {U : Finset (Fin L)}
    (h : ∀ j, j<D → hit T (a+j) = hit U (b+j)) : Quad.edges T a D = Quad.edges U b D := by
  have he : Quad.slab hm a D T = Quad.slab hl b D U := by
    ext i
    have hh := h i.val i.isLt
    rw [Quad.slab_hit hm T a D i,Quad.slab_hit hl U b D i] at hh
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp hh
  rw [Quad.edges,Quad.edges,Quad.arc_line hm,Quad.arc_line hl,he]
theorem A_match (hm : 0<M) (hl : 0<L) {T : Finset (Fin M)} {U : Finset (Fin L)}
    (h : ∀ j, j<D → hit T (a+j) = hit U (b+j)) (j : ℕ) :
    A a D T j = A b D U j := by
  have hh (i : ℕ) : Quad.edges T (a+i) (D-i) = Quad.edges U (b+i) (D-i) := by
    apply edges_match hm hl
    intro k hk;rw [add_assoc,add_assoc];exact h _ (by omega)
  rw [A,A,hh,hh]
theorem full_pattern (hm : 0<M) (T : Finset (Fin M)) :
    Admits N H ρ c C T ↔ Admits N H ρ c C (Quad.slab hm 0 (4*N+1) T) := by
  let U := Quad.slab hm 0 (4*N+1) T
  have he (j : ℕ) (hj : j < 4*N+1) : hit T j = hit U j := by
    have ht := Quad.slab_hit hm T 0 (4*N+1) ⟨j,hj⟩
    rw [Nat.zero_add] at ht
    rw [hit_lt U hj];exact ht
  have ha (n : ℕ) (hn : n ≤ 2*N) :
      A (first N n) (len n) T = A (first N n) (len n) U := by
    funext j
    apply A_match hm (by omega)
    intro k hk;exact he _ (by unfold first;unfold len at hk;omega)
  constructor
  · rintro ⟨n,hn,hu,h⟩;rw [ha n hu] at h;exact ⟨n,hn,hu,h⟩
  · rintro ⟨n,hn,hu,h⟩;exact ⟨n,hn,hu,by rw [ha n hu];exact h⟩

def window (n : ℕ) (X : Counts) := observe (Gaps.sites (len n)) (shift (-(n:ℤ)) X)
theorem window_hit (X : Counts) {j : ℕ} (hj : j < len n) :
    hit (window n X) j = decide (X ((j:ℤ)-n) = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [hit_fin _ ⟨j,hj⟩,decide_eq_true_eq,window,observe,readBits,mem_filter]
  change _ ∧ decide (X ((j:ℤ)+ -(n:ℤ)) = 1) = true ↔ _
  rw [decide_eq_true_eq,sub_eq_add_neg,and_iff_right (mem_univ _)]
/-- The first subsequent occupied site is inspected only up to the right end. -/
def oddStart (n : ℕ) (X : Counts) (j : ℕ) : ℝ :=
  if X ((j:ℤ)-n) = 1 then
    (edge (some (color j)) (arc (window n X) (j+1) (len n-(j+1))).head? : ℝ)
  else 0
theorem window_start (X : Counts) {j : ℕ} (hj : j < len n) :
    A 0 (len n) (window n X) j = oddStart n X j := by
  rw [A,Nat.zero_add,Nat.zero_add,show len n-j=len n-(j+1)+1 by omega]
  change start _ _ _ = _
  simp only [start_at,window_hit X hj,oddStart,decide_eq_true_eq]
def Chosen (N : ℕ) (H ρ c C : ℝ) (X : Counts) :=
  ∃ n, N ≤ n ∧ n ≤ 2*N ∧ Decomp N n H ρ c C (oddStart n X)
theorem centered_pattern (X : Counts) :
    Admits N H ρ c C (observe (Gaps.sites (4*N+1)) (shift (-((2*N:ℕ):ℤ)) X)) ↔
    Chosen N H ρ c C X := by
  let T := observe (Gaps.sites (4*N+1)) (shift (-((2*N:ℕ):ℤ)) X)
  have he (n : ℕ) (hn : n ≤ 2*N) (j : ℕ) (hj : j < len n) :
      A (first N n) (len n) T j = oddStart n X j := by
    rw [← window_start X hj]
    apply A_match (by omega) (by unfold len;omega)
    intro k hk;rw [Nat.zero_add,window_hit X hk]
    have ht : first N n+k < 4*N+1 := by unfold first;unfold len at hk;omega
    apply Bool.eq_iff_iff.mpr
    rw [hit_fin _ ⟨_,ht⟩,decide_eq_true_eq]
    unfold T observe readBits
    rw [mem_filter,and_iff_right (mem_univ _)]
    change decide (X (((first N n+k:ℕ):ℤ)+ -((2*N:ℕ):ℤ)) = 1) = true ↔ _
    rw [decide_eq_true_eq]
    rw [show ((first N n + k : ℕ):ℤ) + (-((2*N:ℕ):ℤ)) = (k:ℤ)-n by unfold first;omega]
  constructor
  · rintro ⟨n,hn,hu,b,e,hb,hf,hj⟩
    exact ⟨n,hn,hu,b,e,hb,hf,fun j h => by rw [← he n hu j h]; exact hj j h⟩
  · rintro ⟨n,hn,hu,b,e,hb,hf,hj⟩
    exact ⟨n,hn,hu,b,e,hb,hf,fun j h => by rw [he n hu j h]; exact hj j h⟩

end Mimics.Cuts
