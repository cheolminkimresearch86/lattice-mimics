module

public import Work2.Pair

@[expose] public section

/-! Alternative to the pair-spectrum inversion in Section 2. Adjacent half-grid
cardinal samples isolate the possible alternating component. -/

namespace Work2

noncomputable def adjacentCardinal (j : ℤ) (x : ℝ) : ℝ :=
  sineKernel (2*x-j) + sineKernel (2*x-j-1)

theorem sineKernel_int (n : ℤ) : sineKernel (n : ℝ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [sineKernel_of_ne_zero (by exact_mod_cast hn), mul_comm, Real.sin_int_mul_pi, if_neg hn, zero_div]

theorem adjacentCardinal_sample (j k : ℤ) :
    adjacentCardinal j ((k:ℝ)/2) = (if k = j then 1 else 0) + (if k = j+1 then 1 else 0) := by
  have h₁ : 2*((k:ℝ)/2)-j = ((k-j : ℤ):ℝ) := by push_cast; ring
  have h₂ : 2*((k:ℝ)/2)-j-1 = ((k-j-1 : ℤ):ℝ) := by push_cast; ring
  have hk₁ : k-j=0 ↔ k=j := by omega
  have hk₂ : k-j-1=0 ↔ k=j+1 := by omega
  rw [adjacentCardinal, h₂, h₁, sineKernel_int, sineKernel_int]
  simp only [hk₁, hk₂]

/-- Exact cancellation of the two long sinc tails, used to dominate dilated
cardinal tests. The apparent poles are removable in `adjacentCardinal`. -/
theorem adjacentCardinal_cancel (j : ℤ) (x : ℝ) (h₀ : 2*x-j ≠ 0) (h₁ : 2*x-j-1 ≠ 0) :
    adjacentCardinal j x = -Real.sin (Real.pi*(2*x-j)) /
      (Real.pi*(2*x-j)*(2*x-j-1)) := by
  simp only [adjacentCardinal, sineKernel_of_ne_zero h₀, sineKernel_of_ne_zero h₁]
  have ht : Real.pi * (2*x-j-1) = Real.pi * (2*x-j) - Real.pi := by ring
  conv_lhs => rw [show Real.sin (Real.pi*(2*x-j-1)) = -Real.sin (Real.pi*(2*x-j)) by rw [ht, Real.sin_sub_pi]]
  field_simp [h₀, h₁, Real.pi_ne_zero]
  ring

/-- Summing a sampled cardinal test against any real sequence reduces exactly
to its two adjacent weights. No decay assumption on those weights is needed. -/
theorem adjacentCardinal_tsum (a : ℤ → ℝ) (j : ℤ) :
    (∑' k : ℤ, a k * adjacentCardinal j ((k:ℝ)/2)) = a j + a (j+1) := by
  have h (k : ℤ) : a k * adjacentCardinal j ((k:ℝ)/2) =
      (if k = j then a j else 0) + (if k = j+1 then a (j+1) else 0) := by
    rw [adjacentCardinal_sample]
    split_ifs <;> simp_all
  simp_rw [h]
  have hs (i : ℤ) : Summable (fun k : ℤ => if k=i then a i else 0) :=
    (hasSum_ite_eq i (a i)).summable
  rw [(hs j).tsum_add (hs (j+1))]
  simp

/-- The two-point recursion fixes all integer weights from the mass at zero,
including negative indices. -/
theorem adjacentCardinal_rigidity (a b : ℤ → ℝ)
    (h : ∀ j : ℤ, (∑' k : ℤ, a k * adjacentCardinal j ((k:ℝ)/2)) =
      ∑' k : ℤ, b k * adjacentCardinal j ((k:ℝ)/2)) (j : ℤ) :
    a j - b j = (-1 : ℝ)^j * (a 0-b 0) := by
  simp_rw [adjacentCardinal_tsum] at h
  induction j using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih => rw [zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0)]; linarith [h k]
  | pred k _ ih =>
    have hk := h (k-1)
    have hw := zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0) (k-1)
    rw [sub_add_cancel] at hw hk
    rw [hw] at ih
    linarith

#print axioms sineKernel_int
#print axioms adjacentCardinal_sample
#print axioms adjacentCardinal_cancel
#print axioms adjacentCardinal_tsum
#print axioms adjacentCardinal_rigidity

end Work2
