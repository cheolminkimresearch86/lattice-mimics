module

public import Mimics.CycleFourier

@[expose] public section
/-! Removing the carrier phase. On a short displacement the sinc quotient
has the correct diagonal and a nonsingular limit. -/
noncomputable section
open Real Matrix
open scoped ComplexConjugate Matrix
namespace Mimics.Cycle

def central (M L : ℕ) (d : ℝ) : ℝ :=
  (L / (M : ℝ)) * sinc (π * (L / (M : ℝ) * d)) / sinc (angle M d)

def phase (M L : ℕ) (x : ℝ) : ℂ := wave ((L - (1 : ℝ)) * angle M x)

theorem central_zero (M L : ℕ) : central M L 0 = L / (M : ℝ) := by
  simp [central, angle]

theorem central_sine {M L : ℕ} (hl : 0 < L) {d : ℝ}
    (hd : |d| < (M : ℝ)) (hne : d ≠ 0) :
    central M L d = sin (L * angle M d) / ((M : ℝ) * sin (angle M d)) := by
  have hm : 0 < (M : ℝ) := (abs_nonneg _).trans_lt hd
  have hx : angle M d ≠ 0 := div_ne_zero (mul_ne_zero pi_pos.ne' hne) hm.ne'
  have he : π * (L / (M : ℝ) * d) = L * angle M d := by unfold angle; ring
  have hs := sin_angle_ne hd hne
  have hn : (L : ℝ) ≠ 0 := by positivity
  rw [central, he, sinc_of_ne_zero (mul_ne_zero hn hx), sinc_of_ne_zero hx]
  field_simp

theorem raw_gauge {M L : ℕ} (hl : 0 < L) {x y : ℝ} (hd : |x - y| < (M : ℝ)) :
    raw M L (x - y) = phase M L x * (central M L (x - y) : ℂ) * conj (phase M L y) := by
  have hu : phase M L x * conj (phase M L y) =
      wave (L * angle M (x-y) - angle M (x-y)) := by
    rw [phase, phase, conj_wave, ← wave_add]
    congr 1
    unfold angle
    ring
  rw [mul_right_comm, hu]
  by_cases he : x - y = 0
  · rw [he, raw_zero, central_zero]
    simp [angle]
  · rw [raw, series_sine L (sin_angle_ne hd he), central_sine hl hd he]
    push_cast
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_phase (M L : ℕ) (f : ι → ℝ) :
    let D := diagonal fun i => phase M L (f i)
    Dᴴ * D = 1 := by
  dsimp only
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_diagonal, phase, ← wave_add]
  · simp [Matrix.mul_diagonal, h]

theorem det_gauge {M L : ℕ} (hl : 0 < L) (f : ι → ℝ)
    (hd : ∀ i j, |f i - f j| < (M : ℝ)) :
    (Matrix.of fun i j => raw M L (f i - f j)).det =
    (((Matrix.of fun i j => central M L (f i - f j)).det : ℝ) : ℂ) := by
  let D := diagonal fun i => phase M L (f i)
  let A := Matrix.of fun i j => central M L (f i - f j)
  let B := A.map Complex.ofReal
  have he : (Matrix.of fun i j => raw M L (f i - f j)) = D * B * Dᴴ := by
    ext i j
    simp [D, B, A, diagonal_mul, mul_diagonal, raw_gauge hl (hd i j)]
  have hu : Dᴴ * D = 1 := unitary_phase M L f
  have hb : B.det = (A.det : ℂ) := (Complex.ofRealHom.map_det A).symm
  rw [he, det_mul, det_mul, mul_comm _ (Dᴴ.det), ← mul_assoc, ← det_mul, hu, det_one, one_mul, hb]

end Mimics.Cycle
