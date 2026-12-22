module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

abbrev Family (ι : Type) := Finset (Finset ι)
abbrev Weight (ι : Type) := Finset ι → ℝ
def yes (s : Family ι) (i : ι) := s.filter (i ∈ ·)
def no (s : Family ι) (i : ι) := s.filter (i ∉ ·)
def mass (w : Weight ι) (s : Family ι) := ∑ t ∈ s, w t
def val (w : Weight ι) (s : Family ι) (f : Weight ι) := ∑ t ∈ s, w t * f t
def D (w : Weight ι) (s : Family ι) (f : Weight ι) (i : ι) :=
  mass w s * val w (yes s i) f - mass w (yes s i) * val w s f

def Pair (w : Weight ι) (s : Family ι) (i j : ι) : Prop :=
  mass w (yes (yes s j) i) * mass w (no s j) ≤
  mass w (yes (no s j) i) * mass w (yes s j)

variable (w : Weight ι) (s : Family ι) (f : Weight ι) (i j : ι)

theorem split_mass : mass w s = mass w (yes s i) + mass w (no s i) :=
  (sum_filter_add_sum_filter_not s (i ∈ ·) w).symm

theorem split_val : val w s f = val w (yes s i) f + val w (no s i) f :=
  (sum_filter_add_sum_filter_not s (i ∈ ·) (fun t => w t * f t)).symm

theorem D_cross : D w s f i =
    val w (yes s i) f * mass w (no s i) - val w (no s i) f * mass w (yes s i) := by
  rw [D,split_mass w s i, split_val w s f i]
  ring

theorem split_yes_mass : mass w (yes s i) =
    mass w (yes (yes s j) i) + mass w (yes (no s j) i) := by
  rw [split_mass w (yes s i) j]
  simp only [yes,no,filter_filter]
  simp [and_comm]

theorem split_yes_val : val w (yes s i) f =
    val w (yes (yes s j) i) f + val w (yes (no s j) i) f := by
  rw [split_val w (yes s i) f j]
  simp only [yes,no,filter_filter]
  simp [and_comm]

/-- Total covariance after a binary observation, without dividing by any mass. -/
theorem decompose :
    mass w (yes s j) * mass w (no s j) * D w s f i =
      mass w s * (mass w (no s j) * D w (yes s j) f i +
        mass w (yes s j) * D w (no s j) f i) +
      (mass w (yes (yes s j) i) * mass w (no s j) -
        mass w (yes (no s j) i) * mass w (yes s j)) * D w s f j := by
  rw [D_cross w s f j]
  unfold D
  rw [split_yes_mass w s i j,split_yes_val w s f i j,split_mass w s j,split_val w s f j]
  ring

omit [DecidableEq ι] in
theorem mass_mono {s t : Family ι} (hw : ∀ x, 0 ≤ w x) (h : s ⊆ t) :
    mass w s ≤ mass w t := sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

omit [DecidableEq ι] in
theorem mass_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ mass w s :=
  sum_nonneg (fun t _ => hw t)

theorem yes_mass_le (hw : ∀ x, 0 ≤ w x) : mass w (yes s i) ≤ mass w s :=
  mass_mono w hw (filter_subset _ _)

end Mimics.Cover
