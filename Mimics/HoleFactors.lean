module

public import Mimics.HoleBandwidth
public import Mimics.HoleVector

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform

def root (d y x : ℝ) := sin (π * (d*(x-y)))

def strand (d s : ℝ) (j n : ℕ) (x : ℝ) :=
  ∏ i ∈ range n, root d (((j+i:ℕ):ℝ)*s) x

theorem strand_succ (d s : ℝ) (j n : ℕ) (x : ℝ) :
    strand d s j (n+1) x = strand d s j n x * root d (((j+n:ℕ):ℝ)*s) x :=
  prod_range_succ _ _

theorem root_split (d y x : ℝ) :
    (root d y x : ℂ) = (2 * Complex.I)⁻¹ *
      (conj (modulation (d/2) y) * modulation (d/2) x -
       conj (modulation (-(d/2)) y) * modulation (-(d/2)) x) := by
  rw [W8.modulation_product,W8.modulation_product]
  let a := π * (d*(x-y))
  rw [modulation,modulation,show 2*π*(d/2)*(x-y) = a by dsimp [a];ring,
      show 2*π*(-(d/2))*(x-y) = -a by dsimp [a];ring,
      Complex.ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  change ((sin a : ℝ):ℂ) = _
  rw [Complex.ofReal_sin]
  field_simp [Complex.I_ne_zero]
  ring

theorem Width.factor {d R : ℝ} (hd : 0 < d) {u : ℝ → ℂ} (h : Width R u) (y : ℝ) :
    Width (R+d/2) (fun x => u x * (root d y x : ℂ)) := by
  have hp := h.modulate (d/2)
  have hn := h.modulate (-(d/2))
  rw [abs_of_pos (half_pos hd)] at hp
  rw [abs_neg, abs_of_pos (half_pos hd)] at hn
  convert ((hp.scale (conj (modulation (d/2) y))).sub
    (hn.scale (conj (modulation (-(d/2)) y)))).scale (2 * Complex.I)⁻¹ using 1
  funext x
  rw [root_split]
  ring


theorem Width.strand_sq {d R : ℝ} (hd : 0 < d) {u : ℝ → ℂ} (h : Width R u)
    (s : ℝ) (j n : ℕ) :
    Width (R+n*d) (fun x => u x * (strand d s j n x : ℂ)^2) := by
  induction n with
  | zero => simpa [strand] using h
  | succ n ih =>
    let y := ((j+n:ℕ):ℝ)*s
    convert (ih.factor hd y).factor hd y using 1
    · push_cast;ring
    · funext x
      rw [strand_succ,Complex.ofReal_mul]
      dsimp [y]
      ring

theorem PW.factor {d t : ℝ} {u : ℝ → ℂ}
    (hp : PW (fun x => modulation (t+d/2) x * u x))
    (hn : PW (fun x => modulation (t+ -(d/2)) x * u x)) (y : ℝ) :
    PW (fun x => modulation t x * (u x * (root d y x : ℂ))) := by
  convert ((hp.scale (conj (modulation (d/2) y))).sub
    (hn.scale (conj (modulation (-(d/2)) y)))).scale (2 * Complex.I)⁻¹ using 1
  funext x
  rw [root_split,osc_add,osc_add]
  ring

theorem strand_vector {d : ℝ} (hd : 0 < d) (s : ℝ) (j n : ℕ)
    (t : ℝ) (ht : |t| + (n+1)*d/2 ≤ 1/2) :
    PW (fun x => modulation t x * ((sineKernel (d*(x-s)) * strand d s j n x : ℝ):ℂ)) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at ht
    simpa [strand] using window_vector hd ht s
  | succ n ih =>
    push_cast at ht
    have hp := ih (t+d/2) (by linarith [abs_add_le t (d/2),abs_of_pos (half_pos hd)])
    have hn := ih (t+ -(d/2)) (by
      linarith [abs_add_le t (-(d/2)),abs_neg (d/2),abs_of_pos (half_pos hd)])
    simp_rw [strand_succ,← mul_assoc (sineKernel _) (strand _ _ _ _ _),Complex.ofReal_mul]
    simpa only [Complex.ofReal_mul] using PW.factor hp hn (((j+n:ℕ):ℝ)*s)

end Mimics.Hole
