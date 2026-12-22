module

public import Mimics.RayShape

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t r k : ℕ} {x y d q B : ℝ}


def Mesh (q : ℝ) := q = 0 ∨ q = 1/2 ∨ q = 1

theorem mesh_pos (hq : Mesh q) : 0 ≤ q ∧ q ≤ 1 := by
  rcases hq with h|h|h <;> rw [h] <;> norm_num

theorem mesh_gap (hq : Mesh q) (k d : ℕ) (h : (k:ℝ)+q ≠ d) :
    1/2 ≤ |(k:ℝ)+q-d| := by
  rcases lt_trichotomy k d with hk|hk|hk
  · have hl : (k:ℝ)+1 ≤ d := by exact_mod_cast hk
    have hl' : (k:ℝ)+1 = d ∨ (k:ℝ)+2 ≤ d := by
      exact_mod_cast (show k+1 = d ∨ k+2 ≤ d by omega)
    apply le_trans _ (neg_le_abs _)
    rcases hq with hh|hh|hh <;> rcases hl' with h'|h' <;> first | linarith | exact (h (by linarith)).elim
  · subst d
    apply le_trans _ (le_abs_self _)
    rcases hq with hh|hh|hh <;> first | linarith | exact (h (by linarith)).elim
  · have hl : (d:ℝ)+1 ≤ k := by exact_mod_cast hk
    exact le_trans (by linarith [(mesh_pos hq).1]) (le_abs_self _)

theorem ray_near {d : ℕ} (hd : d < M) (hr : min d (M-d) = r) (hq : Mesh q) (hk : k < M/2) :
    |ray M d (k+q)| ≤ 3*log (2+r:ℝ) := by
  have hm : 0 < M := by omega
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hu : (k:ℝ)+q ≤ M/2 := by
    have hh : 2*((k:ℝ)+1) ≤ M := by exact_mod_cast (show 2*(k+1) ≤ M by omega)
    linarith [(mesh_pos hq).2]
  have hp : 0 ≤ (k:ℝ)+q := add_nonneg (by positivity) (mesh_pos hq).1
  unfold ray
  split
  next => rw [abs_zero]; linarith [log_floor r]
  next hh =>
    have hx : 1/2 ≤ |(k:ℝ)+q| := by
      simpa using mesh_gap hq k 0 (by simpa using (not_or.mp hh).1)
    have hd' : (d:ℝ)+1 ≤ M := by exact_mod_cast hd
    have hy := sn_unit hm (mesh_gap hq k d (not_or.mp hh).2)
      (abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩)
    have hz := sn_unit hm hx (by rw [abs_of_nonneg hp];linarith)
    refine (log_shift (by positivity) hy hz
      ((sn_shift M _ _).trans (sn_upper hm hd hr))).trans ?_
    rw [div_div_div_cancel_right₀ (by positivity : (M:ℝ) ≠ 0)]
    have h1 : log (1+4*r:ℝ) ≤ log ((2+r:ℝ)^2) :=
      log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
    rw [Real.log_pow] at h1
    push_cast at h1
    rw [div_one]
    linarith [log_floor r]

theorem ray_far {d : ℕ} (hd : d < M) (hr : min d (M-d) = r) (hr' : 0 < r)
    (hq : Mesh q) (hk : k < M/2) (h : 4*r ≤ k) :
    |ray M d (k+q)| ≤ 4*(r:ℝ)/k := by
  have hm : 0 < M := by omega
  have hp : 0 < k := by omega
  have hh : 2*((k:ℝ)+1) ≤ M := by exact_mod_cast (show 2*(k+1) ≤ M by omega)
  have hi : 4*(r:ℝ) ≤ k := by exact_mod_cast h
  obtain ⟨hq1,hq2⟩ := mesh_pos hq
  have hl := sn_low (x:=k+q) hm (by positivity) (by linarith)
  have hdif := (sn_shift M (k+q) d).trans (sn_upper hm hd hr)
  have hu : (k:ℝ)/M ≤ sn M (k+q-d) := by
    have ht : ((k:ℝ)+4*r)/M ≤ 2*(k+q)/M :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [add_div] at ht
    linarith [(abs_le.mp hdif).1]
  have hv : (k:ℝ)/M ≤ sn M (k+q) :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hl
  unfold ray
  split
  next => rw [abs_zero]; positivity
  refine (log_shift (by positivity) hu hv hdif).trans ?_
  rw [div_div_div_cancel_right₀ (by positivity : (M:ℝ) ≠ 0)]
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+4*(r:ℝ)/k)]

theorem ray_shape {d : ℕ} (hd : d < M) (hr : min d (M-d) = r) (hr' : 0 < r)
    (hq : Mesh q) :
    Shape (fun k => ray M d (k+q)) r (M/2) := by
  refine ⟨fun _ hk => ray_near hd hr hq hk,fun _ hk => ray_far hd hr hr' hq hk,?_⟩
  intro B hb
  refine ⟨fun k => chart M B d (k+q),fun _ _ => chart_bound hb,?_⟩
  intro k hk h1 h2
  have h0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht : (d:ℝ) < M := by exact_mod_cast hd
  have he : (k:ℝ)+3 ≤ M := by exact_mod_cast (show k+3 ≤ M by omega)
  exact chart_step hb h0 ht (by linarith [(mesh_pos hq).1,Nat.cast_nonneg (α:=ℝ) k])
    (by push_cast; linarith) (by push_cast;linarith [(mesh_pos hq).2]) h1 h2

end Mimics.Quad
