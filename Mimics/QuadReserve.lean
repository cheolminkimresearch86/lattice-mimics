module

public import Mimics.QuadScale

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Thin Frequency MeasureTheory Filter Topology
variable {a B : ℝ} {P : Measure Counts}

def Reserved (a B p β γ r : ℝ) : Prop :=
  p ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < γ ∧ r < β ∧ β < 1-2*(B+1-p)*a-10*γ ∧
  Tendsto (fun n : ℕ => cyclic (size a (n+1)) (n+1) (kept p (n+1)) /
    (size a (n+1) : ℝ)) atTop (𝓝 r) ∧
  ∀ L : ℕ, 0 < L → L-1+band B L < size a L ∧
    (degree B p L:ℝ) < (size a L:ℝ)/2 - β * size a L / 2 - 5 * γ * size a L

theorem reserve (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    a*(1+B) < 1 ∧ (∀ θ : ℝ, Mimic B (fixed ha θ P)) ∧
    ∃ p β γ r, Reserved a B p β γ r := by
  have hs := (strict_match a ⟨ha,ha'⟩ P hp).1
  have hi := below_implies_interior ((le_max_right _ _).trans_lt hs) h
  refine ⟨hi,sampling_match a B ha hi.le P hp,?_⟩
  let d := 1 - 2*a*B - rho P
  have hd : 0 < d := by unfold d; unfold threshold at h; linarith
  have h1 : d < 1 := by
    unfold d
    linarith [mul_pos ha hb,(le_max_left _ _).trans_lt hs]
  let p := 1-d/8
  have hpp : p ∈ Set.Ioo (0:ℝ) 1 := by unfold p; constructor <;> linarith
  obtain ⟨Q,_,_,_,ht,_,hu⟩ := frequency a ⟨ha,ha'⟩ P hp p ⟨hpp.1,hpp.2.le⟩
  let β := rho P + d/4
  let γ := d/40
  have hβ : β < 1-2*(B+1-p)*a-10*γ := by
    unfold p β γ
    have he : d = 1 - 2*a*B - rho P := rfl
    linarith [mul_lt_mul_of_pos_left ha' hd]
  exact ⟨p,β,γ,rho (maskLaw P Q),hpp,by unfold γ; positivity,
    hu.trans_lt (by unfold β; linarith),hβ,ht _ _ _ (scheme ⟨ha,ha'⟩ hpp),
    fun _ hL => room ha hb hpp hi hβ hL⟩

end Mimics.Quad
