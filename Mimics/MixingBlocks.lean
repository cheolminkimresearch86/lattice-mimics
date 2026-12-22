module

public import Mimics.BinaryShift
public import Work2.SineFourier

@[expose] public section
/-! Paper I §2.2. The two off-diagonal blocks vanish, even if
the two unshifted cylinders have common coordinates. -/
noncomputable section
open Filter Topology MeasureTheory Set Matrix
namespace Mimics.Binary

theorem kernel_symm (a : ℝ) (i j : ℤ) : Kernel a i j = Kernel a j i := by
  unfold Kernel
  rw [show (i : ℝ) - j = -((j : ℝ) - i) by ring, mul_neg, Work2.sineKernel_neg]

theorem kernel_decay {a : ℝ} (ha : 0 < a) (i j : ℤ) :
    Tendsto (fun n : ℕ => Kernel a (i + n) j) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (↑(i + (n : ℤ)) : ℝ) - j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hn.eventually (eventually_ge_atTop (b + j - i))] with n h
    push_cast
    linarith
  have hv := ht.const_mul_atTop ha
  have he := Work2.tendsto_sineKernel_of_abs_atTop
    (tendsto_atTop_mono (fun n => le_abs_self _) hv)
  simpa only [Kernel, mul_zero] using he.const_mul a

def blockSites (I J : Finset ℤ) (n : ℕ) : (I ⊕ J) → ℤ :=
  Sum.elim (fun i => i.val) (fun j => j.val + n)

theorem block_injective (I J : Finset ℤ) :
    ∀ᶠ n in atTop, Function.Injective (blockSites I J n) := by
  have sep : ∀ᶠ n : ℕ in atTop, ∀ i : I, ∀ j : J, i.val < j.val + n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (i.val - j.val).toNat] with n hn
    omega
  filter_upwards [sep] with n hn
  rintro (i|j) (k|l) he
  · exact congrArg Sum.inl (Subtype.ext he)
  · exact ((hn i l).ne he).elim
  · exact ((hn k j).ne he.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (add_right_cancel he))

theorem block_event (I J : Finset ℤ) (n : ℕ) :
    hit I ∩ move n ⁻¹' hit J = test (blockSites I J n) := by
  ext x
  simp [test, blockSites, hit, move, Sum.forall]

def mixing (P : Measure Ω) (E F : Set Ω) : Prop :=
  Tendsto (fun n : ℕ => P.real (E ∩ move n ⁻¹' F)) atTop (𝓝 (P.real E * P.real F))

theorem mixing_hit {P : Measure Ω} {a : ℝ} (ha : 0 < a) (h : DPP a P)
    (I J : Finset ℤ) : mixing P (hit I) (hit J) := by
  let A : Matrix I I ℝ := .of fun i j => Kernel a i.val j.val
  let B : Matrix J J ℝ := .of fun i j => Kernel a i.val j.val
  let C : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℝ := fun n =>
    .of fun i j => Kernel a (blockSites I J n i) (blockSites I J n j)
  have hl : Tendsto (fun n => (C n).det) atTop (𝓝 (fromBlocks A 0 0 B).det) := by
    apply Mimics.Cycle.det_limit
    rintro (i|j) (k|l)
    · exact tendsto_const_nhds
    · change Tendsto (fun n : ℕ => Kernel a i.val (l.val + n)) _ (𝓝 0)
      simp_rw [kernel_symm a i.val]
      exact kernel_decay ha _ _
    · exact kernel_decay ha _ _
    · change Tendsto (fun n : ℕ => Kernel a (j.val + n) (l.val + n)) _ (𝓝 (Kernel a j.val l.val))
      simp only [kernel_shift]
      exact tendsto_const_nhds
  rw [det_fromBlocks_zero₂₁] at hl
  unfold mixing
  rw [h.2, h.2]
  apply hl.congr'
  filter_upwards [block_injective I J] with n hn
  rw [block_event, labelled h _ hn]
  rfl

end Mimics.Binary
