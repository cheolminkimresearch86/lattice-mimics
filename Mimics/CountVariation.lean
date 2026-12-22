module

public import Mimics.CountPolynomial

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {μ : ℕ → Law} {ν : Law} {a : ℝ} {P : Measure Counts}

def block (J : Finset ℤ) (N : Counts) : J → ℕ := fun i => N i.val

theorem block_clopen (J : Finset ℤ) (E : Set (J → ℕ)) :
    IsClopen (block J ⁻¹' E) :=
  (isClopen_discrete E).preimage (continuous_pi fun i => continuous_apply i.val)

theorem block_prob (ht : Tendsto μ atTop (𝓝 ν)) (J : Finset ℤ) (E : Set (J → ℕ)) :
    Tendsto (fun i => (μ i : Measure Counts).real (block J ⁻¹' E)) atTop
      (𝓝 ((ν : Measure Counts).real (block J ⁻¹' E))) := by
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto ht (block_clopen J E))

def TV (J : Finset ℤ) (P Q : Measure Counts) (ε : ℝ) :=
  ∀ E : Set (J → ℕ), |Q.real (block J ⁻¹' E) - P.real (block J ⁻¹' E)| < ε

theorem block_tv (ht : Tendsto μ atTop (𝓝 ν)) (hp : Sampled a ν)
    (J : Finset ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, TV J ν (μ n) ε := by
  let S := Set.Iic (1 : J → ℕ)
  have hS : S.Finite := by
    refine (Set.finite_range (fun y : J → Fin 2 => fun i => (y i).val)).subset ?_
    exact fun x hx => ⟨fun i => ⟨x i,Nat.lt_succ_of_le (hx i)⟩,rfl⟩
  have hf : Finite S := hS
  let restrict (E : Set S) := (Subtype.val '' E : Set (J → ℕ))
  have hh : ∀ᶠ n in atTop, ∀ E : Set S,
      (ν : Measure Counts).real (block J ⁻¹' restrict E) - ε <
      (μ n : Measure Counts).real (block J ⁻¹' restrict E) :=
    eventually_all.mpr fun E => (block_prob ht J (restrict E)).eventually
      (lt_mem_nhds (sub_lt_self _ he))
  filter_upwards [hh] with n hn
  have hl (E : Set (J → ℕ)) :
      (ν : Measure Counts).real (block J ⁻¹' E) - ε < (μ n : Measure Counts).real (block J ⁻¹' E) := by
    let U : Set S := Subtype.val ⁻¹' E
    have heq : block J ⁻¹' E =ᵐ[(ν : Measure Counts)] block J ⁻¹' restrict U := by
      filter_upwards [hp.2.1] with N hN
      have hN' : block J N ∈ S := fun j => hN j.val
      change (block J N ∈ E) ↔ (block J N ∈ restrict U)
      exact ⟨fun h => ⟨⟨_,hN'⟩,h,rfl⟩,by rintro ⟨y,hy,he'⟩; exact he' ▸ (show y.val ∈ E from hy)⟩
    rw [measureReal_congr heq]
    refine (hn U).trans_le (measureReal_mono (Set.preimage_mono ?_))
    exact Set.image_preimage_subset _ _
  intro E
  have hu := hl Eᶜ
  have hm := (block_clopen J E).2.measurableSet
  rw [Set.preimage_compl,measureReal_compl hm,measureReal_compl hm,probReal_univ,probReal_univ] at hu
  rw [abs_lt]
  constructor <;> linarith [hl E]

theorem contact_zero (hp : Sampled a P) : contact P = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hp.2.1] with N hN
  change ((N 0).descFactorial 2:ℝ) = 0
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show N 0 < 2 from Nat.lt_succ_of_le (hN 0)), Nat.cast_zero]

theorem contact_limit (ht : Tendsto μ atTop (𝓝 ν)) (hp : Sampled a ν) (hb : Bounds μ) :
    Tendsto (fun n => contact (μ n)) atTop (𝓝 0) := by
  let f (N : Counts) := ((N 0).descFactorial 2 : ℝ)
  have hf : Continuous f :=
    (continuous_of_discreteTopology (f:=fun n : ℕ => (n.descFactorial 2:ℝ))).comp (continuous_apply 0)
  obtain ⟨C,hc,hu⟩ := hb 4 (by decide)
  rw [← contact_zero hp]
  apply weak_moment ht hf hc
  filter_upwards [hu] with n hn
  have hle (N : Counts) : f N ^ 2 ≤ (N 0:ℝ)^4 := by
    unfold f
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.descFactorial_le_pow (N 0) 2) 2
  have hi : Integrable (fun N => f N ^ 2) (μ n : Measure Counts) := by
    refine (hn 0).1.mono' (hf.pow 2).aestronglyMeasurable (ae_of_all _ fun N => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle N
  exact ⟨hi,(integral_mono hi (hn 0).1 hle).trans (hn 0).2⟩

end Mimics.Stability
