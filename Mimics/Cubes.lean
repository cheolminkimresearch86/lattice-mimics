module

public import Mimics.Dilation
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section
/-! Integer translates of the right-closed cube and a rigorous integral
interchange. All sums are over the full coordinate lattice. -/
noncomputable section
open MeasureTheory Filter Set Work2.Model
namespace Mimics.Sampling
variable {r : ℕ}

abbrev Sites (r : ℕ) := Fin r → ℤ
def vec (j : Sites r) : Coordinates r := fun i => (j i : ℝ)

@[simp] theorem vec_add (j k : Sites r) : vec (j+k) = vec j + vec k := by
  ext i
  simp [vec]

def cube (r : ℕ) := {x : Coordinates r | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
def tile (j : Sites r) := {x : Coordinates r | x - vec j ∈ cube r}

theorem cube_meas (r : ℕ) : MeasurableSet (cube r) := by
  simp only [cube, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioc

theorem tile_meas (j : Sites r) : MeasurableSet (tile j) :=
  (measurable_id.sub measurable_const) (cube_meas _)

theorem tile_char (j : Sites r) (x : Coordinates r) :
    x ∈ tile j ↔ ∀ i, ⌈x i⌉ = j i + 1 := by
  unfold tile cube vec
  simp only [mem_ofPred_eq, Pi.sub_apply, mem_Ioc]
  apply forall_congr'
  intro i
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem disjoint_tiles (r : ℕ) : Pairwise (Function.onFun Disjoint (@tile r)) := by
  intro j k hjk
  refine Set.disjoint_left.mpr fun x h1 h2 => hjk ?_
  funext i
  exact add_right_cancel (((tile_char j x).mp h1 i).symm.trans ((tile_char k x).mp h2 i))

theorem cover_tiles (r : ℕ) : (⋃ j : Sites r, tile j) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, (tile_char _ x).mpr fun i => by simp⟩

theorem tile_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Coordinates r → E) (j : Sites r) :
    (∫ x in tile j, g x) = ∫ x in cube r, g (x + vec j) := by
  rw [← integral_indicator (tile_meas _), ← integral_indicator (cube_meas _),
    ← integral_add_right_eq_self ((tile j).indicator g) (vec j)]
  apply integral_congr_ae
  filter_upwards with x
  have hh : x + vec j - vec j = x := add_sub_cancel_right _ _
  have he : x + vec j ∈ tile j ↔ x ∈ cube r := by
    change x + vec j - vec j ∈ cube r ↔ _
    rw [hh]
  by_cases h : x ∈ cube r
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (he.not.mpr h), indicator_of_notMem h]

theorem tile_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Coordinates r → E} (hg : Integrable g) :
    HasSum (fun j : Sites r => ∫ x in cube r, g (x + vec j)) (∫ x, g x) := by
  have h := hasSum_integral_iUnion tile_meas (disjoint_tiles r)
    (hg.integrableOn (s := ⋃ j : Sites r, tile j))
  simpa only [cover_tiles, setIntegral_univ, tile_integral] using h

theorem unfold_integral {g : Coordinates r → ℂ} (hg : Integrable g) :
    (∫ x in cube r, ∑' j : Sites r, g (x + vec j)) = ∫ x, g x := by
  have hi (j : Sites r) : Integrable (fun x => g (x + vec j)) (volume.restrict (cube r)) :=
    (hg.comp_add_right (vec j)).integrableOn
  rw [← integral_tsum_of_summable_integral_norm hi (tile_sum hg.norm).summable]
  exact (tile_sum hg).tsum_eq

end Mimics.Sampling
