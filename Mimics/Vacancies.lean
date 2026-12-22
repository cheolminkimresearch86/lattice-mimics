module

public import Mimics.Patterns
public import Work2.W8RobustDensity

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Mimics.Gaps
variable {a : ℝ} {P : Measure Counts}

open FiniteLaw Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The trace argument of Work2.W8.abs_sineDensity_le_one with arbitrary mean. -/
theorem determinant_le {A : Matrix ι ι ℝ} (h : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hd : ∀ i, A i i = c) : A.det ≤ c ^ Fintype.card ι := by
  let e := h.isHermitian.eigenvalues
  have he (i) : 0 ≤ e i := h.eigenvalues_nonneg _
  have ht : A.trace = ∑ i, e i := h.isHermitian.trace_eq_sum_eigenvalues
  have hz : (∑ i, (e i/c - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← ht]
    simp [Matrix.trace, hd, hc.ne']
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  change ∏ i, e i ≤ _
  calc
    _ ≤ ∏ i, (c * Real.exp (e i/c - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => he i) fun i _ => ?_
      rw [mul_comm, ← div_le_iff₀ hc]
      linarith [Real.add_one_le_exp (e i/c - 1)]
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, hz]; simp

def blank (s : ι → ℤ) : Set Counts := {N | ∀ i, N (s i) = 0}

omit [DecidableEq ι] in
theorem blank_meas (s : ι → ℤ) : MeasurableSet (blank s) := by
  simp only [blank, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (s i) (measurableSet_singleton _)

theorem blank_det (hp : Sampled a P) (s : ι → ℤ) (hs : Function.Injective s) :
    P.real (blank s) = (1 - Arc.block a s).det := by
  have he : encode ⁻¹' blank s = pattern s ∅ (∅ : Finset ι)ᶜ := by
    ext x
    simp [blank,pattern,encode]
  have hg : rows (Arc.block a s) ∅ ∅ = 1 - Arc.block a s := by
    ext i j
    simp [rows]
  rw [← roundtrip hp, map_measureReal_apply encode_meas (blank_meas s), he,
    exact_pattern (decodes hp) s hs, atom, hg]

theorem blank_le (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) (s : ι → ℤ)
    (hs : Function.Injective s) : P.real (blank s) ≤ (1-a) ^ Fintype.card ι := by
  rw [blank_det hp s hs]
  apply determinant_le (Arc.upper ha s hs).posSemidef (sub_pos.mpr ha.2)
  intro i
  simp [Arc.block,Kernel]

def sites (n : ℕ) (i : Fin n) : ℤ := i.val
theorem sites_inj (n : ℕ) : Function.Injective (sites n) := by
  intro i j h
  simpa [sites,Fin.ext_iff] using h

def vac (n : ℕ) : Set Counts := {N | ∀ j : ℤ, 0 ≤ j → j < n → N j = 0}

theorem vac_blank (n : ℕ) : vac n = blank (sites n) := by
  ext N
  constructor
  · intro h i
    exact h _ (by simp [sites]) (by simp [sites])
  · intro h j h0 hn
    simpa [sites, Int.toNat_of_nonneg h0] using h ⟨j.toNat, by omega⟩

theorem vac_meas (n : ℕ) : MeasurableSet (vac n) := by
  rw [vac_blank]
  exact blank_meas _

theorem vac_le (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) (n : ℕ) :
    P.real (vac n) ≤ (1-a)^n := by
  simpa [vac_blank] using blank_le ha hp (sites n) (sites_inj n)

theorem vac_summable (ha : a ∈ Ioo (0 : ℝ) 1) (hp : Sampled a P) :
    Summable fun n => P.real (vac n) :=
  Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (vac_le ha hp)
    (summable_geometric_of_lt_one (sub_nonneg.mpr ha.2.le) (sub_lt_self _ ha.1))

end Mimics.Gaps
