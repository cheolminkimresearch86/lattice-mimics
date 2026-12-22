module

public import Mimics.BlockLaw

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]
open Binary Mimics.Cycle Filter Topology MeasureTheory
variable [Fintype ι] {a : ℝ} {P : Measure Counts} {s : ι → ℤ}

open scoped Classical in
omit [DecidableEq ι] in
theorem cycle_average {M L : ℕ} (hm : 0 < M) (s : ι → ℤ) (f : Weight ι) :
    (∑ S, prob M L S * f (restrictBits (residue hm ∘ s) S)) =
      ∑ T, (Binary.mass hm L).real (cylinder s T) * f T := by
  classical
  have he (T : Finset ι) : (Binary.mass hm L).real (cylinder s T) =
      ∑ S, if Binary.lift hm S ∈ cylinder s T then prob M L S else 0 := by
    rw [Measure.real,mass_event,ENNReal.toReal_ofReal (sum_nonneg fun _ _ =>
      FiniteLaw.weight_nonneg _ _),sum_filter]
  simp_rw [he, sum_mul]
  rw [sum_comm (s := (univ : Finset (Finset ι)))]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single (restrictBits (residue hm ∘ s) S)]
  · simp [cylinder,restrict_lift]
  · intro T _ hn
    simp [cylinder,restrict_lift,Ne.symm hn]
  · simp

omit [DecidableEq ι] in
theorem average_limit (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (s : ι → ℤ) (f : Weight ι) :
    Tendsto (fun n => ∑ S, prob (period n) (modes a n) S *
      f (restrictBits (residue (period_pos n) ∘ s) S)) atTop
      (𝓝 (∑ T, localLaw P s T * f T)) := by
  simp_rw [cycle_average (period_pos _)]
  apply tendsto_finsetSum
  intro T _
  have ht := clopen_limit ha.1 period_pos (fun n => (modes_lt ha n).le)
    period_top (modes_ratio ha.1.le) (decodes hp) (read_clopen s T)
  rw [map_measureReal_apply decode_meas (read_clopen s T).1.measurableSet] at ht
  exact ht.mul_const _

theorem local_mgf (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hs : Function.Injective s) {c : ι → ℝ} {f : Weight ι} (hf : Osc c f) (u : ℝ) :
    (∑ T, localLaw P s T * Real.exp (u * f T)) ≤
      Real.exp (u*(∑ T, localLaw P s T * f T) + u^2*(∑ j,c j^2)/2) := by
  refine le_of_tendsto_of_tendsto
    (average_limit ha hp s (fun T => Real.exp (u*f T)))
    ((((average_limit ha hp s f).const_mul u).add_const (u^2*(∑ j,c j^2)/2)).rexp) ?_
  filter_upwards [residue_eventual hs] with n hn
  have ht := projection_mgf _ (fourier_orthogonal (modes_lt ha n).le (period_pos n))
    (restrict_osc hn hf) u
  rw [cost_sum hn] at ht
  exact ht

end Mimics.Cover
