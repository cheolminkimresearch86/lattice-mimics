module
public import Mimics.SevenOdds
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
open scoped Classical
set_option maxHeartbeats 1400000
variable {ι : Type} {M : ℕ} (G : Blocks ι M)

theorem mixed_sym (i j : ι) : mixed G i j = mixed G j i := by
  unfold mixed slope left right
  have he (l k) := symmK (atB G i l) (atB G j k)
  by_cases h : i=j
  · rw [h]
  simp only [he]
  ring

theorem c_symm (i j : ι) : coupling G (i,j) = coupling G (j,i) := by
  by_cases h : i=j
  · rw [h]
  simp [coupling,h,Ne.symm h,mixed_sym G i j]

theorem span (i j : ι) (h : G.pos i + 256 ≤ G.pos j) :
    |coupling G (i,j)| ≤ 2*(diff M (G.pos j-G.pos i-4)-diff M (G.pos j-G.pos i+3)) := by
  let d := G.pos j-G.pos i
  have hm := G.room j
  have hd : 256 ≤ d := by dsimp [d];omega
  have hu : d+6<M := by dsimp [d];omega
  have hh (l : ℕ) (h1 : 1 ≤ l) (h5 : l ≤ 5) :
      diff M (d+3)-diff M (d-4) ≤ slope G i (atB G j l) ∧ slope G i (atB G j l) ≤ 0 := by
    refine ⟨?_,outside G i _ (.inr (by rw [at_val];omega))⟩
    rw [after G i _ (by rw [at_val];omega),tailStep,at_val,Nat.mod_eq_of_lt (by omega)]
    apply sub_le_sub
    · apply diff_anti <;> (try dsimp [d]) <;> omega
    · apply diff_anti <;> (try dsimp [d]) <;> omega
  have h1 := hh 1 (by decide) (by decide)
  have h2 := hh 2 (by decide) (by decide)
  have h4 := hh 4 (by decide) (by decide)
  have h5 := hh 5 (by decide) (by decide)
  rw [coupling,ite_eq_right (show i ≠ j by intro e; rw [e] at h; omega),mixed,left,right,abs_le]
  unfold d at *
  constructor <;> linarith

theorem telescope (S : Finset ι) (d : ι → ℕ)
    (sep : ∀ j k, j ∈ S → k ∈ S → j ≠ k → d j + 256 ≤ d k ∨ d k + 256 ≤ d j)
    (hm : ∀ j ∈ S, 2*(d j+4) ≤ M)
    (r : ℕ) (hr : 0 < r) (hr' : 2*(r+1) ≤ M) (hrd : ∀ j ∈ S, r+4 ≤ d j) :
    ∑ j ∈ S, (diff M (d j-4)-diff M (d j+3)) ≤ diff M r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases hs : S.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty];exact chord_mono hr hr'
    obtain ⟨j,hj,hmin⟩ := exists_min_image S d hs
    have hjd := hrd j hj
    have hjm := hm j hj
    have h1 : ∀ k ∈ S.erase j, d j+3+4 ≤ d k := by
      intro k hk
      obtain ⟨hn,hk⟩ := mem_erase.mp hk
      have := hmin k hk
      have := sep k j hk hj hn
      omega
    have hh := ih (S.erase j) (erase_ssubset hj) (fun k l hk hl => sep k l
      (mem_of_mem_erase hk) (mem_of_mem_erase hl)) (fun k hk => hm k (mem_of_mem_erase hk))
      (d j+3) (by omega) (by omega) h1
    rw [← add_sum_erase S _ hj]
    linarith [diff_anti hr (show r≤d j-4 by omega) (show d j-4+1<M by omega)]

theorem side (hs : Sparse G) (i : ι) (S : Finset ι) (d : ι → ℕ)
    (hd : ∀ j ∈ S, G.pos i + 256 ≤ G.pos j ∧ d j = G.pos j-G.pos i ∨
      G.pos j + 256 ≤ G.pos i ∧ d j = G.pos i-G.pos j)
    (sep : ∀ j k, j ∈ S → k ∈ S → j ≠ k → d j + 256 ≤ d k ∨ d k + 256 ≤ d j) :
    ∑ j ∈ S, |coupling G (i,j)| ≤ 2/252 := by
  by_cases h : S.Nonempty
  case neg => norm_num [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨j,hj⟩ := h
  have hw : 2*(252+1) ≤ M := by have := hd j hj;have := hs.2 i;have := hs.2 j;omega
  have ht := telescope S d sep
    (fun k hk => by have := hd k hk;have := hs.2 i;have := hs.2 k;omega)
    252 (by decide) hw (fun k hk => by have := hd k hk;omega)
  have hb := diff_le (by decide : 0<252) (by omega : 252+1<M)
  norm_num at hb
  refine (sum_le_sum (s:=S) (g:=fun k => 2*(diff M (d k-4)-diff M (d k+3))) ?_).trans ?_
  · intro k hk
    rcases hd k hk with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h2];exact span G i k h1
    · rw [h2,c_symm];exact span G k i h1
  · rw [← mul_sum];linarith
end Mimics.Seven
