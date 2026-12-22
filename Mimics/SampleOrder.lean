module

public import Mimics.Domination
public import Mimics.BlockLimit

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]
open Binary Mimics.Cycle Filter Topology MeasureTheory
variable [Fintype ι] {a : ℝ} {P : Measure Counts} {s : ι → ℤ}

omit [DecidableEq ι] in
theorem restrict_mono {κ : Type} [DecidableEq κ] (e : ι → κ) : Monotone (restrictBits e) := by
  intro S T h i hi
  obtain ⟨_,hs⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _, h hs⟩

omit [DecidableEq ι] in
theorem average_mono {b : ℝ} {Q : Measure Counts}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hp : Sampled a P) (hq : Sampled b Q) (s : ι → ℤ)
    {f : Weight ι} (hf : Monotone f) :
    (∫ N, f (observe s N) ∂P) ≤ ∫ N, f (observe s N) ∂Q := by
  let _ := hp.1
  let _ := hq.1
  have ha' : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,hab.trans_lt hb⟩
  have hb' : b ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans_le hab,hb⟩
  rw [integral_local,integral_local]
  refine le_of_tendsto_of_tendsto (average_limit ha' hp s f) (average_limit hb' hq s f) ?_
  filter_upwards with n
  have hm : modes a n ≤ modes b n := Nat.floor_mono
    (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
  exact mode_mono (period_pos n) hm (modes_lt hb' n).le
    (hf.comp (restrict_mono (residue (period_pos n) ∘ s)))

omit [DecidableEq ι] in
theorem integrable_local [IsProbabilityMeasure P] (s : ι → ℤ) (f : Weight ι) :
    Integrable (fun N => f (observe s N)) P := by
  let g (t : Finset ι) := Set.indicator {N | observe s N = t} (fun _ => f t)
  have he (N : Counts) : f (observe s N) = ∑ t, g t N := by
    rw [sum_eq_single (observe s N)]
    · simp [g]
    · intro t _ hn
      simp [g,Ne.symm hn]
    · simp
  simp_rw [he]
  exact integrable_finsetSum _ fun t _ => (integrable_const _).indicator (observe_meas s t)

end Mimics.Cover
