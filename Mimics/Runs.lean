module

public import Mimics.Vacancies

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Mimics.Gaps
variable {a : ℝ} {P : Measure Counts}

def V (P : Measure Counts) (n : ℕ) : ℝ := P.real (vac n)

def run (n : ℕ) : Set Counts := {N | N ∈ vac n ∧ N n = 1}

def gap (d : ℕ) : Set Counts :=
  {N | N 0 = 1 ∧ N (d : ℤ) = 1 ∧ ∀ j : ℤ, 0 < j → j < d → N j = 0}

def b (P : Measure Counts) (n : ℕ) : ℝ := P.real (run n)
def p (P : Measure Counts) (n : ℕ) : ℝ := P.real (gap (n+1))

theorem run_meas (n : ℕ) : MeasurableSet (run n) :=
  (vac_meas n).inter (measurable_pi_apply (n : ℤ) (measurableSet_singleton (1 : ℕ)))

theorem vac_zero (hp : Sampled a P) : V P 0 = 1 := by
  have h : vac 0 = univ := by
    ext N
    simp only [vac, mem_ofPred_eq, mem_univ, iff_true]
    intro j hj hj'
    omega
  let _ := hp.1
  simp [V,h,Measure.real]

theorem vac_one (hp : Sampled a P) : V P 1 = 1-a := by
  unfold V
  rw [vac_blank, blank_det hp _ (sites_inj 1), Matrix.det_fin_one]
  simp [Arc.block, Kernel]

theorem b_eq (hp : Sampled a P) (n : ℕ) : b P n = V P n - V P (n+1) := by
  let _ := hp.1
  have he : run n =ᵐ[P] (vac n \ vac (n+1)) := by
    filter_upwards [hp.2.1] with N hN
    constructor
    · rintro ⟨h,he⟩
      exact ⟨h, fun hv => by have := hv n (by omega) (by omega); omega⟩
    · rintro ⟨h,ht⟩
      refine ⟨h, ?_⟩
      by_contra hn
      apply ht
      intro j hj hj'
      rcases lt_or_eq_of_le (show j ≤ n by omega) with hl|rfl
      · exact h j hj hl
      · have := hN n
        omega
  have hs : vac (n+1) ⊆ vac n := fun _ h j hj hj' => h j hj (by omega)
  exact (measureReal_congr he).trans (measureReal_sdiff hs (vac_meas _))

theorem shifted_run (n : ℕ) (N : Counts) :
    shift 1 N ∈ run n ↔ N (↑(n+1 : ℕ)) = 1 ∧ ∀ j : ℤ, 0 < j → j < ↑(n+1 : ℕ) → N j = 0 := by
  simp only [run, vac, shift, mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨h,h1⟩
    refine ⟨h1, fun j hj hk => ?_⟩
    simpa using h (j-1) (by omega) (by omega)
  · rintro ⟨h1,h⟩
    exact ⟨fun j hj hk => h _ (by omega) (by omega),h1⟩

theorem p_eq (hp : Sampled a P) (n : ℕ) : p P n = b P n - b P (n+1) := by
  let _ := hp.1
  have hs : run (n+1) ⊆ shift 1 ⁻¹' run n := by
    rintro N ⟨hv,h1⟩
    exact (shifted_run _ _).mpr ⟨h1,fun j hj hk => hv j hj.le hk⟩
  have he : gap (n+1) =ᵐ[P] (shift 1 ⁻¹' run n \ run (n+1)) := by
    filter_upwards [hp.2.1] with N hN
    simp only [mem_sdiff,mem_preimage,shifted_run]
    constructor
    · rintro ⟨h0,h1,hv⟩
      exact ⟨⟨h1,hv⟩,fun h => by have := h.1 0 le_rfl (by omega); omega⟩
    · rintro ⟨⟨h1,hv⟩,hn⟩
      refine ⟨?_,h1,hv⟩
      by_contra ht
      refine hn ⟨?_,h1⟩
      intro j hj hk
      rcases hj.eq_or_lt with rfl|hl
      · have := hN 0
        omega
      · exact hv j hl hk
  have hm : Measurable (shift 1) := (translateIndices 1).measurable
  unfold p b
  rw [measureReal_congr he, measureReal_sdiff hs (run_meas _),
    ← map_measureReal_apply hm (run_meas n),Binary.reference_stationary hp]

theorem second_difference (hp : Sampled a P) (n : ℕ) :
    p P n = V P n - 2*V P (n+1) + V P (n+2) := by
  rw [p_eq hp,b_eq hp,b_eq hp]
  ring

end Mimics.Gaps
