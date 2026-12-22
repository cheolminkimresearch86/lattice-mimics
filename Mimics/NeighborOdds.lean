module

public import Mimics.FieldOrder

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {ι : Type} {M : ℕ} (G : Blocks ι M)
def Sparse := (∀ i j, i ≠ j → G.pos i + 256 ≤ G.pos j ∨ G.pos j + 256 ≤ G.pos i) ∧
  ∀ i, 2*(G.pos i+4) ≤ M

theorem grad_near (h : Sparse G) (i : ι) (k : Fin M) (hk : 2*k.val ≤ M) :
    |grad G i k| ≤ 1 := by
  have := h.2 i
  have hh (n : ℕ) (hn : 0 < n) (hm : 2*(n+1) ≤ M) : |diff M n| ≤ 1 := by
    rw [abs_of_nonneg (chord_mono hn hm)]
    exact (diff_le hn (by omega : n+1<M)).trans ((div_le_one (by positivity)).mpr
      (by exact_mod_cast hn))
  by_cases h1 : k.val < G.pos i+1
  · rw [grad_left G i k h1,abs_neg]; apply hh <;> omega
  by_cases h2 : G.pos i+2 < k.val
  · rw [grad_right G i k h2]; apply hh <;> omega
  have := Lv G i; have := Rv G i
  rw [grad,ite_eq_left (by omega)];norm_num

theorem grad_order (i j : ι) (k : Fin M) (h : G.pos i < G.pos j)
    (hk : k.val < G.pos i+1 ∨ G.pos j+2 < k.val) :
    grad G i k ≤ grad G j k := by
  have := G.room j
  rcases hk with hk|hk
  · rw [grad_left G i k hk,grad_left G j k (by omega),neg_le_neg_iff]
    apply diff_anti <;> omega
  · rw [grad_right G i k (by omega),grad_right G j k hk]
    apply diff_anti <;> omega

/-- Adjacent opposite words replace the global Fourier multiplier estimate.
Outside the pair the log-odds difference is pointwise nonpositive. -/
theorem force_order (h : Sparse G) (T : Finset (Fin M)) (hc : Canon G T)
    {i j : ι} (hi : Eligible G T i) (hj : Eligible G T j)
    (hn : G.pos j = G.pos i + 256) : force G T i - force G T j ≤ 1032 := by
  rw [grad_sum G T hc hi,grad_sum G T hc hj,← mul_sub,← sum_sub_distrib]
  let U := Icc (G.pos i+1) (G.pos j+2)
  have hcard : U.card = 258 := by simp [U,Nat.card_Icc];omega
  have hu : (T.filter (fun k => k.val ∈ U)).card ≤ 258 := by
    rw [← hcard]
    exact card_le_card_of_injOn Fin.val (fun k hk => (mem_filter.mp hk).2)
      Fin.val_injective.injOn
  have hh : ∑ k ∈ T, (grad G i k-grad G j k) ≤ ∑ k ∈ T, if k.val ∈ U then (2:ℝ) else 0 := by
    refine sum_le_sum fun k _ => ?_
    split
    next he =>
      have ht := mem_Icc.mp he
      have hk : 2*k.val ≤ M := by have := h.2 j;omega
      linarith [(abs_le.mp (grad_near G h i k hk)).2,(abs_le.mp (grad_near G h j k hk)).1]
    next he =>
      simp only [U,mem_Icc] at he
      exact sub_nonpos.mpr (grad_order G i j k (by omega) (by omega))
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hh
  have hx : ((T.filter (fun k => k.val ∈ U)).card:ℝ) ≤ 258 := by exact_mod_cast hu
  linarith

theorem side_bill (i : ι) (S : Finset ι) (d : ι → ℕ)
    (hd : Set.InjOn d S) (hm : ∀ j ∈ S, 256 ≤ d j ∧ 2*(d j+1) ≤ M)
    (he : ∀ j ∈ S, coupling G (i,j) = diff M (d j-1) - diff M (d j)) :
    ∑ j ∈ S, coupling G (i,j) ≤ 1/255 := by
  by_cases hs : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨j,hj⟩ := hs
  let r := M/2-1
  have hr : 256 ≤ r := by have := hm j hj; unfold r; omega
  let f := fun n => diff M n - diff M (n+1)
  have hu : ∑ j ∈ S, coupling G (i,j) = ∑ n ∈ S.image (fun k => d k-1), f n := by
    rw [sum_image]
    · refine sum_congr rfl fun k hk => ?_
      have := hm k hk
      simp [he k hk,f,show d k-1+1=d k by omega]
    · intro k hk l hl heq; simp at heq
      exact hd hk hl (by have := hm k hk;have := hm l hl;omega)
  rw [hu]
  calc
    _ ≤ ∑ n ∈ Ico 255 r, f n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
        have := hm k hk
        rw [mem_Ico];unfold r;omega
      · intro n hn _
        rw [mem_Ico] at hn
        unfold r at hn
        exact sub_nonneg.mpr (diff_drop (by omega) (by omega : n+2<M)).le
    _ ≤ _ := by
      unfold f
      rw [sum_Ico_eq_sub _ (by omega : 255 ≤ r),sum_range_sub',sum_range_sub']
      have ht := diff_le (by decide : 0<255) (by unfold r at hr;omega : 255+1<M)
      norm_num at ht
      linarith [chord_mono (by omega : 0<r) (by unfold r; omega : 2*(r+1)≤M)]

end Mimics.Cuts
