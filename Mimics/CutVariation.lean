module

public import Mimics.CutLaw

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

/-- Zero-based coordinates. Right endpoint excluded. -/
def box (l r j : ℕ) : ℝ := if l ≤ j ∧ j < r then 1 else 0
def V (D : ℕ) (w : ℕ → ℝ) := ∑ j ∈ range D, max (w j-w (j+1)) 0
def W (D : ℕ) (w : ℕ → ℝ) := (∀ j, 0 ≤ w j) ∧ ∀ j, D ≤ j → w j = 0

theorem layers (D : ℕ) (P : (ℕ → ℝ) → ℝ → Prop)
    (zero : P (fun _ => 0) 0)
    (step : ∀ w v, P w v → ∀ l r : ℕ, l < r → r ≤ D → ∀ d : ℝ, 0 < d →
      P (fun j => w j + d * box l r j) (v+d)) (w : ℕ → ℝ) (h : W D w) :
    P w (V D w) := by
  let S := fun f : ℕ → ℝ => (range D).filter (fun j => 0 < f j)
  suffices ∀ n : ℕ, ∀ f, W D f → (S f).card ≤ n → P f (V D f) from this _ w h le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hn
    by_cases hs : (S f).Nonempty
    case neg =>
      have he : f = fun _ => 0 := by
        funext j
        exact (hf.1 j).antisymm' (le_of_not_gt fun hj =>
          hs ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun hj' => by
            rw [hf.2 j hj'] at hj; exact lt_irrefl _ hj),hj⟩⟩)
      simpa [he,V] using zero
    let l := (S f).min' hs
    have hl := mem_filter.mp ((S f).min'_mem hs)
    have hld : l < D := mem_range.mp hl.1
    let B := (Icc l D).filter (fun j => f j = 0)
    have hb : B.Nonempty := ⟨D,mem_filter.mpr ⟨mem_Icc.mpr ⟨hld.le,le_rfl⟩,hf.2 D le_rfl⟩⟩
    let r := B.min' hb
    have hr : r ∈ B := B.min'_mem hb
    obtain ⟨hr',hr0⟩ := mem_filter.mp hr
    obtain ⟨hlr,hrd⟩ := mem_Icc.mp hr'
    have hlt : l < r := hlr.lt_of_ne fun e => hl.2.ne' (show f l = 0 by rw [e,hr0])
    have hi (j : ℕ) (h1 : l ≤ j) (h2 : j < r) : 0 < f j :=
      (hf.1 j).lt_of_ne fun e => h2.not_ge (B.min'_le _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨h1,by omega⟩,e.symm⟩))
    obtain ⟨k,hk,hm⟩ := exists_min_image (Ico l r) f ⟨l,mem_Ico.mpr ⟨le_rfl,hlt⟩⟩
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
    have hd := hi k hk1 hk2
    let g := fun j => f j - f k * box l r j
    have hg : W D g := by
      constructor
      · intro j
        unfold g box
        split
        next hj => rw [mul_one]; exact sub_nonneg.mpr (hm _ (mem_Ico.mpr hj))
        next => simpa using hf.1 j
      · intro j hj
        simp [g,box,hf.2 j hj,show ¬j<r by omega]
    have hs' : S g ⊂ S f := by
      constructor
      · intro j hj
        obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨hj1,hj2.trans_le (sub_le_self _ (mul_nonneg hd.le ?_))⟩
        unfold box; split <;> norm_num
      · intro e
        have hh := (mem_filter.mp (e (mem_filter.mpr ⟨mem_range.mpr (show k < D by omega),hd⟩))).2
        simp [g,box,hk1,hk2] at hh
    have hv : V D f = V D g + f k := by
      have hh : ∑ j ∈ range D, (if j = r-1 then f k else 0) = f k := by
        simp [show r-1 < D by omega]
      conv_rhs => rhs; rw [← hh]
      unfold V
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = r-1
      · have ha : j+1 = r := by omega
        have ht := hm j (mem_Ico.mpr ⟨by omega,by omega⟩)
        simp only [g,box,ha,hr0,ite_eq_left hj,lt_self_iff_false,and_false,↓reduceIte,
          ite_eq_left (show l ≤ j ∧ j < r by omega),mul_one,mul_zero,sub_zero,
          max_eq_left (sub_nonneg.mpr ht),max_eq_left (hf.1 j),sub_add_cancel]
      · rw [ite_eq_right hj,add_zero]
        by_cases he : j+1 = l
        · have hz : f j = 0 := (hf.1 j).antisymm' (le_of_not_gt fun h0 =>
            (show j<l by omega).not_ge ((S f).min'_le _ (mem_filter.mpr
              ⟨mem_range.mpr (by omega),h0⟩)))
          have hz' : g j = 0 := by simp [g,box,hz,show ¬l≤j by omega]
          rw [hz,hz',max_eq_right (by linarith [hf.1 (j+1)]),max_eq_right (by linarith [hg.1 (j+1)])]
        have heq : box l r (j+1) = box l r j := by
          unfold box
          simp only [show (l ≤ j+1 ∧ j+1 < r) ↔ (l ≤ j ∧ j < r) by omega]
        unfold g; rw [heq,sub_sub_sub_cancel_right]
    have he := step g _ (ih _ ((card_lt_card hs').trans_le hn) g hg le_rfl) l r hlt hrd _ hd
    simp only [g,sub_add_cancel] at he
    rw [hv]
    exact he

end Mimics.Cuts
