module

public import Mimics.BinaryExt
public import Mimics.GridSpec65

@[expose] public section
/-! Relabelling the inclusion events and the reference shift. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Mimics.Binary

variable {a : ℝ} {P : Measure Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def test (f : ι → ℤ) : Set Ω := {x | ∀ i, x (f i) = true}

theorem labelled (h : DPP a P) (f : ι → ℤ) (hf : Function.Injective f) :
    P.real (test f) = Matrix.det (fun i j => Kernel a (f i) (f j)) := by
  let I := Finset.univ.image f
  let g : ι → I := fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have he : test f = hit I := by ext x; simp [test, hit, I]
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ he => hf (congrArg Subtype.val he)
    · intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i, Subtype.ext hi⟩
  rw [he, h.2]
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)
    (Matrix.of fun i j : I => Kernel a i.val j.val)).symm

theorem kernel_shift (a : ℝ) (k i j : ℤ) : Kernel a (i + k) (j + k) = Kernel a i j := by
  simp [Kernel]

def move (k : ℤ) (x : Ω) : Ω := fun i => x (i + k)

theorem move_meas (k : ℤ) : Measurable (move k) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem stationary (h : DPP a P) (k : ℤ) : P.map (move k) = P := by
  let _ := h.1
  let _ := (Measure.isProbabilityMeasure_map_iff (move_meas k).aemeasurable).mpr h.1
  apply hit_ext
  intro I
  let f : I → ℤ := fun i => i.val + k
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (add_right_cancel he)
  have he : move k ⁻¹' hit I = test f := by ext x; simp [move, hit, test, f]
  rw [map_measureReal_apply (move_meas k) (hit_clopen I).1.measurableSet, he,
    labelled h f hf, h.2]
  simp only [f, kernel_shift]

theorem reference_stationary {Q : Measure Counts} (h : Sampled a Q) (k : ℤ) :
    Q.map (shift k) = Q := by
  have he : (shift k) ∘ encode = encode ∘ move k := rfl
  have hm : Measurable (shift k) := (translateIndices k).measurable
  calc
    _ = ((Q.map decode).map encode).map (shift k) := by rw [roundtrip h]
    _ = ((Q.map decode).map (move k)).map encode := by
      rw [Measure.map_map hm encode_meas, he, Measure.map_map encode_meas (move_meas k)]
    _ = Q := by rw [stationary (decodes h), roundtrip h]

end Mimics.Binary
