module

public import Mimics.Continuity
public import Mimics.Dilation

@[expose] public section
/-! Closed Fourier boxes for Schwartz tests. This argument uses direct
dominated limits. No passage to nonsmooth frequency cutoffs is made. -/
noncomputable section
open Work2.Model MeasureTheory Set Filter Topology
namespace Mimics
variable {r : ℕ} {X : Measure Config} {B : ℝ}

theorem open_to_closed [IsProbabilityMeasure X] (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B X r) : ClosedAtOrder B X r := by
  intro F hF
  refine ⟨?_, factorial_integrable hB hr h F, ?_⟩
  · filter_upwards [ae_all_orders hB hr h] with C hC
    exact hC r F
  let d (n : ℕ) : ℝ := 1 - (1 / ((n:ℝ)+1))/2
  have hd (n) : 1/2 ≤ d n := by
    have hn : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold d; linarith
  have he (n) : 0 < d n := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hd n)
  have hu (n) : d n < 1 := sub_lt_self _ (by positivity)
  have ht : Tendsto d atTop (𝓝 1) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [d] using (tendsto_const_nhds (x := (1:ℝ))).sub (h0.div_const 2)
  have hc := controlled_dilates F d hd ht
  have heq (n : ℕ) : (∫ C, C.factorialSum (dilated F (d n) (he n)) ∂X) =
      ∫ x, dilated F (d n) (he n) x * (sineDensity x : ℂ) :=
    (h _ (closed_inside (dilated_support hF (he n)) (mul_lt_of_lt_one_left hB (hu n)))).2.2
  exact tendsto_nhds_unique ((factorial_limit hB hr h hc).congr' (Eventually.of_forall heq))
    (reference_limit hr hc)

theorem closed_to_open (h : ClosedAtOrder B X r) : AtOrder B X r :=
  fun F hF => h F (fun ξ hξ i => (hF.2 ξ hξ i).le)

theorem boundary21 : BoundaryGoal := by
  intro B hB X
  constructor
  · intro h
    let _ := h.1
    exact ⟨h.1, fun r hr => open_to_closed hB hr (h.2 r hr)⟩
  · intro h
    exact ⟨h.1, fun r hr => closed_to_open (h.2 r hr)⟩

end Mimics
