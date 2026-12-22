module

public import Mimics.OddsConvolution
public import Mimics.FieldOrder

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {M n d : ℕ}
theorem pair_cycle (hd : 0<d) (i : Fin (2*d)) (f : Fin (2*d) → ℝ) :
    ∑ j, f j = ∑ n ∈ range d,
      (f (residue (by omega : 0<2*d) (i.val+n+1:ℤ)) +
       f (residue (by omega : 0<2*d) (i.val-n:ℤ))) := by
  have hm : 0<2*d := by omega
  let g := fun j : ℕ => residue hm ((i.val:ℤ)-d+1+j)
  let p := fun j : Fin (2*d) => g j.val
  have hi : Function.Injective p := by
    intro j k h
    have he : (i.val:ℤ)-d+1+j.val=(i.val:ℤ)-d+1+k.val := residue_inj hm (by
      exact_mod_cast (show |((i.val:ℤ)-d+1+j.val)-((i.val:ℤ)-d+1+k.val)| < ((2*d:ℕ):ℤ)
        by rw [abs_lt];omega)) h
    exact Fin.ext (by omega)
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,rfl⟩)
  rw [← Equiv.sum_comp e f]
  change ∑ j : Fin (2*d), f (g j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => f (g j)),show range (2*d) = range (d+d) by rw [two_mul],sum_range_add,
    ← sum_range_reflect (fun j => f (g j)) d,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  unfold g
  rw [show (i.val:ℤ)-d+1+↑(d-1-j:ℕ)=(i.val:ℤ)-j by omega,
    show (i.val:ℤ)-d+1+↑(d+j:ℕ)=(i.val:ℤ)+j+1 by omega,add_comm]

theorem reflect_chord (h : n≤M) (hm : 0<M) : chordL M (M-n) = chordL M n := by
  have he : angle M ↑(M-n:ℕ) = π-angle M n := by
    rw [Nat.cast_sub h];unfold angle;field_simp
  rw [chordL,chordL,he,sin_pi_sub]
theorem reflect_diff (h : n<M) : diff M (M-(n+1)) = -diff M n := by
  have hm : 0<M := by omega
  rw [diff,diff,show M-(n+1)+1=M-n by omega,reflect_chord h.le hm,reflect_chord h hm,neg_sub]
theorem residue_short (hm : 0<M) (x : ℤ) (h : -(M:ℤ)<x) (hu : x<2*M) :
    ((residue hm x).val:ℤ) = x ∨ ((residue hm x).val:ℤ) = x+M ∨
    ((residue hm x).val:ℤ) = x-M := by
  rw [residue_val]
  by_cases hn : x<0
  · right;left
    rw [← show (x+M)%M = x%M by rw [Int.add_emod];simp]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hs : x<M
  · exact Or.inl (Int.emod_eq_of_lt (by omega) hs)
  right;right
  rw [← show (x-M)%M = x%M by rw [Int.sub_emod];simp]
  exact Int.emod_eq_of_lt (by omega) (by omega)

variable {ι : Type} (G : Blocks ι (2*d))
theorem right_coefficient (hd : 0<d) (i : ι) (hn : n<d) :
    grad G i (residue (by omega : 0<2*d) ((left G i).val+n+1:ℤ)) =
      if n=0 then 0 else diff (2*d) n := by
  have hm : 0<2*d := by omega
  let k := residue hm ((left G i).val+n+1:ℤ)
  have hl := Lv G i
  have hr := Rv G i
  have hk : k.val = G.pos i+2+n ∨ k.val + 2*d = G.pos i+2+n := by
    have hh := residue_short hm ((left G i).val+n+1:ℤ) (by omega) (by omega)
    unfold k;omega
  change grad G i k = _
  split
  next =>
    have he : k=right G i := Fin.ext (by omega)
    simp [grad,he]
  next =>
    rcases hk with hk|hk
    · rw [grad_right G i _ (by omega),show k.val-(G.pos i+2)=n by omega]
    · rw [grad_left G i _ (by omega),show G.pos i+1-k.val=2*d-(n+1) by omega,
        reflect_diff (by omega : n<2*d),neg_neg]
theorem left_coefficient (hd : 0<d) (i : ι) (hn : n<d) :
    grad G i (residue (by omega : 0<2*d) ((left G i).val-n:ℤ)) =
      if n=0 then 0 else -diff (2*d) n := by
  have hm : 0<2*d := by omega
  let k := residue hm ((left G i).val-n:ℤ)
  have hl := Lv G i
  have hr := Rv G i
  have hk : k.val+n = G.pos i+1 ∨ k.val+n = G.pos i+1+2*d := by
    have hh := residue_short hm ((left G i).val-n:ℤ) (by omega) (by omega)
    unfold k;omega
  change grad G i k = _
  split
  next =>
    have he : k=left G i := Fin.ext (by omega)
    simp [grad,he]
  next =>
    rcases hk with hk|hk
    · rw [grad_left G i _ (by omega),show G.pos i+1-k.val=n by omega]
    · rw [grad_right G i _ (by omega),show k.val-(G.pos i+2)=2*d-(n+1) by omega,
        reflect_diff (by omega : n<2*d)]

end Mimics.Cuts
