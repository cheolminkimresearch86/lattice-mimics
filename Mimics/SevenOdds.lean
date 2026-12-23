module
public import Mimics.SevenSlope
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1500000
variable {ι : Type} {M : ℕ} (G : Blocks ι M) (i : ι)
theorem outside (k : Fin M) (h : k.val < G.pos i ∨ G.pos i+6 < k.val) :
    slope G i k ≤ 0 := by
  have := G.room i
  rcases h with h|h
  · rw [before G i k h,tailStep,sub_nonpos]
    apply diff_anti <;> omega
  · rw [after G i k h,tailStep,sub_nonpos]
    apply diff_anti <;> omega

theorem local_K (j k : ℕ) : kernel (atB G i j) (atB G i k) =
    log (chordL M (j%7-k%7+(k%7-j%7))) := by
  rcases lt_trichotomy (j%7) (k%7) with h|h|h
  · rw [kernel_dist (by simp only [at_val]; omega),at_val,at_val]
    congr 2;omega
  · rw [(block_eq G i i j k).mpr ⟨rfl,h⟩,diagK,h];simp [chordL,Cycle.angle]
  · rw [symmK,kernel_dist (by simp only [at_val];omega),at_val,at_val]
    congr 2;omega

def core := ({atB G i 0,atB G i 2,atB G i 4,atB G i 6} : Finset (Fin M))
def holes := ({atB G i 1,atB G i 3,atB G i 5} : Finset (Fin M))

theorem price (T : Finset (Fin M)) (hc : Canon G T) (hi : Eligible G T i) :
    2*(2*log (chordL M 1)-log (chordL M 2)-log (chordL M 4)) ≤ force G T i ∧
    force G T i ≤ 2*(2*log (chordL M 1)+2*log (chordL M 5)-3*log (chordL M 2)-log (chordL M 4)) := by
  have h1 := hc i hi
  have h2 : right G i ∈ T := by by_contra hn; exact h1 (hi.2.2.2.1.mpr hn)
  have h4 : atB G i 4 ∈ T := by by_contra hn; exact h1 (hi.2.2.2.2.1.mpr hn)
  have h5 : atB G i 5 ∉ T := fun h => h1 (hi.2.2.2.2.2.mpr h)
  unfold left at h1
  unfold right at h2
  have ha : core G i ⊆ T := by simp [Finset.subset_iff,core,hi.1,h2,h4,hi.2.2.1]
  have hb : holes G i ⊆ Tᶜ := by simp [Finset.subset_iff,holes,h1,hi.2.1,h5]
  have h0 (k : Fin M) (hk : k ∉ core G i) (hj : k ∉ holes G i) : slope G i k ≤ 0 := by
    apply outside
    simp only [core,holes,mem_insert,mem_singleton,Fin.ext_iff,at_val] at hk hj
    omega
  have le1 : ∑ k ∈ T, slope G i k ≤ ∑ k ∈ core G i, slope G i k := by
    have he := sum_le_sum_of_subset_of_nonneg (f:=fun k => -slope G i k) ha
      (fun k hk h => neg_nonneg.mpr (h0 k h (fun e => (mem_compl.mp (hb e)) hk)))
    simpa only [sum_neg_distrib,neg_le_neg_iff] using he
  have le2 : ∑ k ∈ Tᶜ, slope G i k ≤ ∑ k ∈ holes G i, slope G i k := by
    have he := sum_le_sum_of_subset_of_nonneg (f:=fun k => -slope G i k) hb
      (fun k hk h => neg_nonneg.mpr (h0 k (fun e => (mem_compl.mp hk) (ha e)) h))
    simpa only [sum_neg_distrib,neg_le_neg_iff] using he
  have he := sum_add_sum_compl T (slope G i)
  rw [slope_zero] at he
  unfold force
  have lo : -2*(∑ k ∈ holes G i, slope G i k) + mixed G i i =
      2*(2*log (chordL M 1)-log (chordL M 2)-log (chordL M 4)) := by
    norm_num [holes,block_eq,slope,mixed,left,right,local_K];ring
  have up : 2*(∑ k ∈ core G i, slope G i k) + mixed G i i =
      2*(2*log (chordL M 1)+2*log (chordL M 5)-3*log (chordL M 2)-log (chordL M 4)) := by
    norm_num [core,block_eq,slope,mixed,left,right,local_K];ring
  constructor <;> linarith

theorem uniform_price (hs : Sparse G) (T : Finset (Fin M)) (hc : Canon G T) (hi : Eligible G T i) :
    -10 ≤ force G T i ∧ force G T i ≤ 10 := by
  have := hs.2 i
  have hb (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 4) : 0 ≤ diff M n ∧ diff M n ≤ 1 := by
    refine ⟨chord_mono hn (by omega),(diff_le hn (by omega : n+1<M)).trans ?_⟩
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  have h := price G i T hc hi
  have h1 := hb 1 (by decide) (by decide)
  have h2 := hb 2 (by decide) (by decide)
  have h3 := hb 3 (by decide) (by decide)
  have h4 := hb 4 (by decide) (by decide)
  norm_num [diff] at h1 h2 h3 h4
  constructor <;> linarith
end Mimics.Seven
