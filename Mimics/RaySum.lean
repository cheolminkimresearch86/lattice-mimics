module

public import Mimics.RayCircle

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t n : ℕ} {A B : ℝ} {f w F : ℕ → ℝ}


variable {a : ℕ} {q v : ℝ}
def forward (a : ℕ) (f : ℕ → ℝ) (k : ℕ) := f (a+k)
def backward (M a : ℕ) (f : ℕ → ℝ) (k : ℕ) := f (a+M-1-k)

theorem block_back (f : ℕ → ℝ) (hn : n ≤ M) (a : ℕ) :
    block (backward M a f) 0 n = block f (a+M-n) n := by
  rw [block,block,← sum_range_reflect (fun k => f (a+M-n+k)) n]
  exact sum_congr rfl fun k hk => by
    rw [backward,zero_add];congr 1;have := mem_range.mp hk;omega

theorem block_turn (f : ℕ → ℝ) (h : ∀ k, f (k+M) = f k) (a : ℕ) :
    block f a M = block f 0 M := by
  have hd := block_add f 0 M a
  have hu := block_add f 0 a M
  have he : block f M a = block f 0 a := by
    simp only [block,zero_add,add_comm M,h]
  rw [zero_add,he,add_comm M] at hd
  rw [zero_add] at hu
  linarith

theorem block_halves (he : M%2 = 0) (f : ℕ → ℝ) (a : ℕ) :
    block f a M = block (forward a f) 0 (M/2) + block (backward M a f) 0 (M/2) := by
  have hh := block_add f a (M/2) (M/2)
  rw [show M/2+M/2=M by omega] at hh
  rw [block_back f (by omega),show a+M-M/2=a+M/2 by omega,hh]
  simp [block,forward]

theorem kernel_zero (j y : Fin M) (q : ℝ) : block (kernel j y q) 0 M = 0 := by
  have hm : 0 < M := by have := j.isLt; omega
  let G := fun z k : ℕ => pot M (sep j y) ((k:ℝ)-q-z)
  have hp (z k : ℕ) : G z (k+M) = G z k := by
    unfold G
    rw [Nat.cast_add,show (k:ℝ)+M-q-z = (k-q-z)+M by ring,pot_period hm]
  have ht (z : ℕ) : block (G z) 0 M = block (fun k => pot M (sep j y) (k-q)) 0 M := by
    rw [← block_turn _ (hp z) z]
    unfold block
    refine sum_congr rfl fun k _ => ?_
    unfold G
    rw [zero_add,Nat.cast_add]
    congr 1
    ring
  have hx : block (kernel j y q) 0 M = block (G j.val) 0 M - block (G y.val) 0 M := by
    simp only [block,kernel,G,sum_sub_distrib]
  rw [hx,ht,ht,sub_self]

def centered (f : ℕ → ℕ) (p : ℝ) (i : ℕ) := (f i:ℝ)-p

theorem block_center (f : ℕ → ℕ) (p : ℝ) (a n : ℕ) :
    block (centered f p) a n = tally f a n - (n:ℝ)*p := by
  simp only [block,centered,tally,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]

theorem mesh_bound (ha : 0 ≤ A) (he : M%2=0) {j y : Fin M} (hj : j ≠ y)
    (h : (a:ℝ)-q-y.val = v) (hv : Mesh v) (f : ℕ → ℕ) (hf : ∀ k, f (k+M) = f k)
    (p : ℝ) (hr : Controlled A (forward a (centered f p)) (M/2))
    (hl : Controlled A (backward M a (centered f p)) (M/2)) :
    |∑ k ∈ range M, (f k:ℝ) * kernel j y q k| ≤ 44820*A*psi (sep j y) := by
  let W := centered f p * kernel j y q
  have hw (k : ℕ) : W (k+M) = W k := by simp [W,centered,hf,kernel_period]
  have hz : (∑ k ∈ range M, (f k:ℝ) * kernel j y q k) = block W 0 M := by
    have hu := kernel_zero j y q
    simp only [block,zero_add] at hu
    simp only [block,W,centered,Pi.mul_apply,zero_add,sub_mul,sum_sub_distrib,← mul_sum,hu,
      mul_zero,sub_zero]
  rw [hz,← block_turn W hw a,block_halves he]
  obtain ⟨hp,hu⟩ := mesh_pos hv
  have hs := sep_pos hj
  have hv' : Mesh (1-v) := by rcases hv with h1|h1|h1 <;> norm_num [h1,Mesh]
  obtain ⟨_,h2,h3⟩ := disp_prop hj
  obtain ⟨_,h4,h5⟩ := disp_prop hj.symm
  rw [sep_symm] at h5
  have hR : |block (forward a W) 0 (M/2)| ≤ 22410*A*psi (sep j y) := by
    refine le_trans (le_of_eq ?_) (scale_bound ha hs hr (ray_shape h2 h3 hs hv))
    unfold block
    congr 1
    refine sum_congr rfl fun k hk => ?_
    simp only [W,forward,Pi.mul_apply,zero_add,kernel_right hj h hp hu (mem_range.mp hk)]
  have hL : |block (backward M a W) 0 (M/2)| ≤ 22410*A*psi (sep j y) := by
    refine le_trans (le_of_eq ?_) (scale_bound ha hs hl (ray_shape h4 h5 hs hv'))
    unfold block
    congr 1
    refine sum_congr rfl fun k hk => ?_
    simp only [W,backward,Pi.mul_apply,zero_add,kernel_left hj h hp hu (mem_range.mp hk)]
  exact (abs_add_le _ _).trans (by linarith)

end Mimics.Quad
