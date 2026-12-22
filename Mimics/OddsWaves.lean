module

public import Mimics.SharpSymbol

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {d M : ℕ}
/-- The cyclic log-odds operator. Offsets n+1 and -n are paired.
The coefficients at 0 and 1 vanish. -/
def convOdds (hd : 0<d) (x : Fin (2*d) → ℂ) (i : Fin (2*d)) :=
  ∑ n ∈ Ico 1 d, (2:ℂ)*diff (2*d) n *
    (x (residue (by omega : 0<2*d) (i.val+n+1:ℤ)) -
      x (residue (by omega : 0<2*d) (i.val-n:ℤ)))
def multiplier (d k : ℕ) := 4*Complex.I*wave (angleK d k)*(symbol d k:ℂ)
theorem multiplier_norm (d k : ℕ) : ‖multiplier d k‖ = 4*|symbol d k| := by
  simp [multiplier,wave,Complex.norm_exp_ofReal_mul_I]
theorem wave_pair (d k n : ℕ) :
    wave (2*((n:ℝ)+1)*angleK d k) - wave (2*(-(n:ℝ))*angleK d k) =
    wave (angleK d k)*(2*Complex.I)*(sinK d k n:ℂ) := by
  let x := angleK d k
  let y := (2*(n:ℝ)+1)*x
  have h1 : wave y-wave (-y) = 2*Complex.I*(sin y:ℂ) := by
    simp only [wave,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_sin];ring
  have e1 : 2*((n:ℝ)+1)*x=x+y := by unfold y;ring
  have e2 : 2*(-(n:ℝ))*x=x+ -y := by unfold y;ring
  change wave (2*((n:ℝ)+1)*x) - wave (2*(-(n:ℝ))*x) = wave x*(2*Complex.I)*(sin y:ℂ)
  rw [e1,e2,wave_add,wave_add,← mul_sub,h1];ring
theorem residue_entry (hm : 0<M) (j : ℤ) (k : ℕ) :
    entry M (residue hm j).val k = entry M j k := by
  let q := j/(M:ℤ)
  have he : ((residue hm j).val:ℝ)+(M:ℝ)*q = j := by
    exact_mod_cast (show ((residue hm j).val:ℤ)+(M:ℤ)*q = j by
      rw [residue_val];exact Int.emod_add_mul_ediv _ _)
  have hx : k*(2*angle M j) =
      k*(2*angle M (residue hm j).val)+2*((↑((k:ℤ)*q):ℝ)*π) := by
    unfold angle;rw [← he];push_cast;field_simp
  unfold entry;rw [hx,wave_add,wave_period,mul_one]
theorem entry_move (hd : 0<d) (i : Fin (2*d)) (k : ℕ) (j : ℤ) :
    entry (2*d) (residue (by omega : 0<2*d) (i.val+j:ℤ)).val k =
    entry (2*d) i.val k * wave (2*j*angleK d k) := by
  rw [residue_entry]
  have he : k*(2*angle (2*d) ((i.val+j:ℤ):ℝ)) =
      k*(2*angle (2*d) i.val)+2*j*angleK d k := by unfold angle angleK stepV;push_cast;ring
  unfold entry;rw [he,wave_add,div_mul_eq_mul_div]
theorem conv_column (hd : 0<d) (k i : Fin (2*d)) :
    convOdds hd (fun j => fourier (2*d) (2*d) j k) i =
      fourier (2*d) (2*d) i k * multiplier d k.val := by
  unfold convOdds multiplier symbol
  rw [Complex.ofReal_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro n _
  simp only [Cycle.fourier,Matrix.of_apply,sub_eq_add_neg (↑i.val : ℤ) (n:ℤ),
    add_assoc (↑i.val : ℤ) (n:ℤ) 1,entry_move hd,Complex.ofReal_mul]
  push_cast
  rw [← mul_sub,wave_pair];ring

end Mimics.Cuts
