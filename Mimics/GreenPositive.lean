module

public import Mimics.BatchBand

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Work2 Work2.Cutoffs
open scoped FourierTransform ContDiff
variable {a d B θ : ℝ} {u : ℝ → ℂ} {f : SchwartzMap ℝ ℂ}


theorem lattice_min {v : ℤ → ℝ} {C : ℝ} (hb : ∀ j, |v j| ≤ C)
    (h : ∀ j, v (j+1) + v (j-1) ≤ 3*v j) : ∀ j, 0 ≤ v j := by
  have ht : BddBelow (Set.range v) :=
    ⟨-C,by rintro _ ⟨i,rfl⟩;exact (abs_le.mp (hb i)).1⟩
  let m := sInf (Set.range v)
  have hm (i) : m ≤ v i := csInf_le ht (Set.mem_range_self i)
  have hl : 2*m/3 ≤ m := by
    apply le_csInf (Set.range_nonempty v)
    rintro _ ⟨i,rfl⟩
    linarith [hm (i+1),hm (i-1),h i]
  intro j
  linarith [hm j]

theorem lattice_strict {v : ℤ → ℝ} {C : ℝ} (hb : ∀ j, |v j| ≤ C)
    (h : ∀ j, v (j+1) + v (j-1) ≤ 3*v j)
    (h0 : v (0+1) + v (0-1) < 3*v 0) : ∀ j, 0 < v j := by
  have hn := lattice_min hb h
  intro i
  induction i using Int.induction_on with
  | zero => linarith [hn (0+1),hn (0-1)]
  | succ i ih =>
    have he := h ((i:ℤ)+1)
    rw [add_sub_cancel_right] at he
    linarith [hn ((i:ℤ)+1+1)]
  | pred i ih =>
    have he := h (-(i:ℤ)-1)
    rw [sub_add_cancel] at he
    linarith [hn (-(i:ℤ)-1-1)]

theorem positive_trace {v : ℤ → ℂ} {w : ℤ → ℝ} {C : ℝ}
    (hb : ∀ j, ‖v j‖ ≤ C) (h : ∀ j, 3*v j - v (j+1) - v (j-1) = (w j:ℂ))
    (hn : ∀ j, 0 ≤ w j) (h0 : 0 < w 0) :
    (∀ j, 0 < (v j).re) ∧ ∀ j, v j = ((v j).re:ℂ) := by
  have hr (j) : 3*(v j).re - (v (j+1)).re - (v (j-1)).re = w j := by
    simpa using congrArg Complex.re (h j)
  have hi (j) : 3*(v j).im - (v (j+1)).im - (v (j-1)).im = 0 := by
    simpa using congrArg Complex.im (h j)
  have h1 := lattice_min (v:=fun j => (v j).im) (fun j =>
    (Complex.abs_im_le_norm _).trans (hb j)) (fun j => by linarith [hi j])
  have h2 := lattice_min (v:=fun j => -(v j).im) (C:=C)
    (fun j => by rw [abs_neg];exact (Complex.abs_im_le_norm _).trans (hb j))
    (fun j => by linarith [hi j])
  refine ⟨lattice_strict (v:=fun j => (v j).re) (fun j =>
    (Complex.abs_re_le_norm _).trans (hb j)) (fun j => by linarith [hr j,hn j])
      (by linarith [hr 0]),fun j => ?_⟩
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im];linarith [h1 j,h2 j]

end Mimics.Pattern
