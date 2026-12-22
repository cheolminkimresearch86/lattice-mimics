module

public import Mimics.Mesh

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate


theorem cdf_ratios {f : ℝ → ℝ}
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → f (x+y) = f x + f y)
    {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, k ≤ n → f ((k:ℝ) * (1/n)) = (k:ℝ) * f (1/n) := by
  intro k hk
  induction k with
  | zero =>
    have he := h 0 0 le_rfl le_rfl (by norm_num)
    simp only [Nat.cast_zero,zero_mul]
    rw [zero_add] at he
    linarith
  | succ k ih =>
    have hx : 0 < (n:ℝ) := by exact_mod_cast hn
    have hb : (k:ℝ) * (1/n) + 1/n ≤ 1 := by
      have hg : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
      field_simp
      linarith
    rw [Nat.cast_succ,add_mul,one_mul,h _ _ (by positivity) (by positivity) hb,ih (by omega)]
    ring

theorem cdf_lower {f : ℝ → ℝ} (hm : Monotone f)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → f (x+y) = f x + f y)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : x * f 1 ≤ f x := by
  rcases hx.2.eq_or_lt with hx1|hx1
  · simp [hx1]
  have hz : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1,hx1⟩
  have hl := (node_limit zero_lt_one hz).neg
  rw [one_mul,neg_neg] at hl
  refine le_of_tendsto (hl.mul_const (f 1)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 := cdf_ratios h hn n le_rfl
  rw [mul_one_div,div_self hn'.ne'] at h1
  have hb : (bin n x:ℝ)*(1/n) ≤ x := by
    rw [mul_one_div,div_le_iff₀ hn']
    exact Nat.floor_le (mul_nonneg hx.1 hn'.le)
  have hu := hm hb
  rw [cdf_ratios h hn _ (bin_le hz n)] at hu
  rw [node,h1]
  convert hu using 1
  field_simp

theorem cdf_linear {f : ℝ → ℝ} (hm : Monotone f)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → f (x+y) = f x + f y)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : f x = x * f 1 := by
  apply le_antisymm _ (cdf_lower hm h hx)
  have he := h x (1-x) hx.1 (by linarith [hx.2]) (by linarith)
  rw [add_sub_cancel] at he
  linarith [cdf_lower hm h (show 1-x ∈ Set.Icc (0:ℝ) 1 from
    ⟨by linarith [hx.2],by linarith [hx.1]⟩)]

end Mimics.Alignment
