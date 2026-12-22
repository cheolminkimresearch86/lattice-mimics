module

public import Mimics.Pullback
public import Mimics.BinaryConvergence

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]
open Binary Mimics.Cycle Filter Topology MeasureTheory
variable [Fintype ι] {a : ℝ} {P : Measure Counts} {s : ι → ℤ}

def readBits (s : ι → ℤ) (x : Ω) : Finset ι := univ.filter (fun i => x (s i) = true)
def observe (s : ι → ℤ) (N : Counts) : Finset ι := readBits s (decode N)
def cylinder (s : ι → ℤ) (T : Finset ι) : Set Ω := {x | readBits s x = T}
def localLaw (P : Measure Counts) (s : ι → ℤ) : Weight ι :=
  fun T => P.real {N | observe s N = T}

omit [DecidableEq ι] in
theorem read_clopen (s : ι → ℤ) (T : Finset ι) : IsClopen (cylinder s T) := by
  have he : cylinder s T =
      ⋂ i, (fun x : Ω => x (s i)) ⁻¹' {b : Bool | b = true ↔ i ∈ T} := by
    ext x
    simp [cylinder,readBits,Finset.ext_iff]
  rw [he]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete _).preimage (continuous_apply _)

omit [DecidableEq ι] in
theorem observe_meas (s : ι → ℤ) (T : Finset ι) :
    MeasurableSet {N | observe s N = T} :=
  decode_meas (read_clopen s T).1.measurableSet

omit [DecidableEq ι] in
theorem integral_local [IsProbabilityMeasure P] (s : ι → ℤ) (f : Weight ι) :
    (∫ N, f (observe s N) ∂P) = ∑ t, localLaw P s t * f t := by
  let g (t : Finset ι) := Set.indicator {N | observe s N = t} (fun _ => f t)
  have he (N : Counts) : f (observe s N) = ∑ t, g t N := by
    rw [sum_eq_single (observe s N)]
    · simp [g]
    · intro t _ hn
      simp [g,Ne.symm hn]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun t _ => (integrable_const _).indicator (observe_meas s t))]
  exact sum_congr rfl fun t _ => integral_indicator_const _ (observe_meas s t)

omit [DecidableEq ι] in
theorem outside_event [IsProbabilityMeasure P] (s : ι → ℤ) (f : Weight ι) (m u : ℝ) :
    P.real {N | u < |f (observe s N)-m|} = mass (localLaw P s) (outside univ f m u) := by
  let T := outside univ f m u
  let E (t : Finset ι) := {N | observe s N = t}
  have hd : (T : Set (Finset ι)).PairwiseDisjoint E := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      h ((show observe s _ = i from hi).symm.trans hj)
  have he : {N | u < |f (observe s N)-m|} = ⋃ t ∈ T, E t := by
    ext N
    simp [T,E,outside]
  rw [he,measureReal_biUnion_finset hd (fun i _ => observe_meas s i)]
  rfl

omit [DecidableEq ι] in
theorem restrict_lift {M : ℕ} (hm : 0 < M) (S : Finset (Fin M)) (s : ι → ℤ) :
    readBits s (Binary.lift hm S) = restrictBits (residue hm ∘ s) S := by
  ext; simp [readBits,Binary.lift,restrictBits]

omit [DecidableEq ι] in
theorem residue_eventual (hs : Function.Injective s) :
    ∀ᶠ n in atTop, Function.Injective (residue (period_pos n) ∘ s) := by
  have hu : Tendsto (fun n => (period n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp period_top
  have hb : ∀ᶠ n in atTop, ∀ i j, |(s i : ℝ) - s j| < (period n : ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hu.eventually (eventually_gt_atTop _)
  filter_upwards [hb] with n hn
  exact fun i j h => hs (residue_inj (period_pos n) (hn i j) h)

end Mimics.Cover
