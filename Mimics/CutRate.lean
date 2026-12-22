module

public import Mimics.CycleCut
public import Mimics.Threshold

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Filter MeasureTheory Topology
variable {a : ℝ} {P : Measure Counts}
theorem unthinned (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Thin.Scheme period (modes a) (modes a) a 1 := by
  refine ⟨ha.1,zero_lt_one,period_pos,fun i => (modes_lt ha i).le,fun _ => le_rfl,
    period_top,modes_ratio ha.1.le,?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(modes_ratio ha.1.le).eventually (lt_mem_nhds ha.1)] with i hi
  have hz : (modes a i:ℝ) ≠ 0 := by
    intro he
    change 0 < (modes a i:ℝ)/period i at hi
    rw [he,zero_div] at hi;exact lt_irrefl _ hi
  exact (div_self hz).symm
theorem cut_rate_limit (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    Tendsto (fun m => rate (period m) (modes a m)) atTop (𝓝 (rho P)) := by
  have h := Binary.decodes hp
  have hr : Thin.Retained a 1 (P.map Binary.decode) :=
    ⟨h.1, fun I => by simpa using h.2 I⟩
  have ht := Frequency.cyclic_limit (unthinned ha) hr (Binary.stationary h 1)
  rw [Binary.roundtrip hp] at ht
  exact ht
theorem eventual_cycle (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      cutProbability H ≤ Pr (prob (period m) (modes a m)) (Admits N H (rho P) c 10000) := by
  obtain ⟨c,hc,h⟩ := cycle_many ha hp
  refine ⟨c,hc,?_⟩
  intro H hh
  filter_upwards [h H hh] with N hn
  have ht := (((cut_rate_limit ha hp).sub_const (rho P)).abs.mul_const (N:ℝ))
  rw [sub_self,abs_zero,zero_mul] at ht
  filter_upwards [hn,ht.eventually (gt_mem_nhds zero_lt_one)] with m hm hm'
  exact hm (rho P) (le_of_lt hm')

end Mimics.Cuts
