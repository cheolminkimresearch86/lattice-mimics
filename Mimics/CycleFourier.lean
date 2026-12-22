module

public import Mimics.CycleSeries
public import Mimics.CycleMatch

@[expose] public section
/-! The first L columns on the M-cycle. The parity restriction is only
needed later for the odd-gap statistic. -/
noncomputable section
open Matrix Finset Real
open scoped ComplexConjugate Matrix
namespace Mimics.Cycle

def entry (M : ℕ) (i k : ℝ) : ℂ := wave (k * (2 * angle M i)) / (√(M : ℝ) : ℂ)

def fourier (M L : ℕ) : Matrix (Fin M) (Fin L) ℂ :=
  .of fun i k => entry M i.val k.val

def raw (M L : ℕ) (d : ℝ) : ℂ := series L (angle M d) / (M : ℂ)

theorem entry_symm (M : ℕ) (i k : ℝ) : entry M i k = entry M k i := by
  unfold entry angle
  congr 2
  ring

theorem entry_product (M : ℕ) (i j k : ℝ) :
    entry M i k * star (entry M j k) = wave (k * (2 * angle M (i - j))) / (M : ℂ) := by
  have hs : (√(M : ℝ) : ℂ) * (√(M : ℝ) : ℂ) = M := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  change entry M i k * conj (entry M j k) = _
  simp only [entry, map_div₀, conj_wave, Complex.conj_ofReal, div_mul_div_comm, hs, ← wave_add]
  congr 2
  unfold angle
  ring

theorem row_product (M L : ℕ) (i j : ℝ) :
    ∑ k : Fin L, entry M i k.val * star (entry M j k.val) = raw M L (i - j) := by
  simp only [entry_product, raw, series, div_eq_mul_inv, Finset.sum_mul]

theorem gram_entry (M L : ℕ) (i j : Fin M) :
    (fourier M L * (fourier M L)ᴴ) i j = raw M L (i.val - (j.val : ℝ)) := by
  rw [Matrix.mul_apply]
  exact row_product M L i.val j.val

theorem raw_zero (M L : ℕ) : raw M L 0 = (L : ℂ) / M := by
  simp [raw, angle, series_zero]

theorem raw_period {M : ℕ} (hm : 0 < M) (L : ℕ) (d : ℝ) (n : ℤ) :
    raw M L (d + n * (M : ℝ)) = raw M L d := by
  have hz : (M : ℝ) ≠ 0 := by positivity
  have he : angle M (d + n * (M : ℝ)) = angle M d + n * π := by
    unfold angle
    field_simp
  simp only [raw, series, he, mul_add, ← wave_pow, wave_add, wave_period, one_pow, mul_one]

theorem fourier_orthogonal {M L : ℕ} (h : L ≤ M) (hm : 0 < M) :
    (fourier M L)ᴴ * fourier M L = 1 := by
  ext i j
  have he : ((fourier M L)ᴴ * fourier M L) i j = raw M M (j.val - (i.val : ℝ)) := by
    rw [Matrix.mul_apply, ← row_product]
    apply Finset.sum_congr rfl
    intro k _
    change star (entry M k.val i.val) * entry M k.val j.val = _
    rw [entry_symm M k.val i.val, entry_symm M k.val j.val, mul_comm]
  rw [he, Matrix.one_apply]
  split
  next hij =>
    subst j
    rw [sub_self, raw_zero, div_self (show (M : ℂ) ≠ 0 by exact_mod_cast hm.ne')]
  next hij =>
    let d : ℤ := (j.val : ℤ) - i.val
    have hn : d ≠ 0 := by
      intro he
      apply hij
      ext
      dsimp [d] at he
      omega
    have hd : |(d : ℝ)| < (M : ℝ) := by
      rw [abs_lt]
      have : -(M : ℤ) < d ∧ d < (M : ℤ) := by dsimp [d]; omega
      exact_mod_cast this
    have hcast : (j.val : ℝ) - i.val = (d : ℝ) := by simp [d]
    rw [hcast, raw, series_cancel d hd hn, zero_div]

abbrev prob (M L : ℕ) := FiniteLaw.weight (fourier M L)

theorem prob_sum {M L : ℕ} (h : L ≤ M) (hm : 0 < M) :
    ∑ S : Finset (Fin M), prob M L S = 1 :=
  FiniteLaw.weight_sum _ (fourier_orthogonal h hm)

theorem prob_inclusion {M L : ℕ} (h : L ≤ M) (hm : 0 < M) (I : Finset (Fin M)) :
    ((∑ S : Finset (Fin M) with I ⊆ S, prob M L S : ℝ) : ℂ) =
      (Matrix.of fun i j : I => raw M L (i.val.val - (j.val.val : ℝ))).det := by
  rw [FiniteLaw.weight_inclusion _ (fourier_orthogonal h hm)]
  unfold FiniteLaw.minor
  congr 1
  ext i j
  exact gram_entry M L i.val j.val

end Mimics.Cycle
