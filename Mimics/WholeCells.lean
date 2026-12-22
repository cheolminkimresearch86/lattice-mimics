module

public import Mimics.InwardStep

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem clip_grid (hj : (j:ℝ) ≤ 2*radius n K + 1) :
    |gridline K (min (Cuts.len n) (j-K)) - (j:ℝ)| ≤ K+1 := by
  rw [←grid_end] at hj
  rw [abs_le]
  unfold gridline at *
  constructor
  · have h1 : j ≤ K + min (Cuts.len n) (j-K) + K + 1 := by
      have h' : j ≤ K + Cuts.len n + K + 1 := by exact_mod_cast hj
      omega
    have h2 : (j:ℝ) ≤ K + (min (Cuts.len n) (j-K):ℕ) + (K:ℝ) + 1 := by exact_mod_cast h1
    linarith
  · have he : (↑(min (Cuts.len n) (j-K)):ℝ) ≤ j := by exact_mod_cast (show min (Cuts.len n) (j-K) ≤ j by omega)
    linarith

theorem clip_pair (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2*radius n K) :
    ∃ i j : ℕ, i ≤ Cuts.len n ∧ j ≤ Cuts.len n ∧
      |gridline K i-p| ≤ (K:ℝ)+2 ∧ |gridline K j-q| ≤ (K:ℝ)+2 ∧
      (i < j → p ≤ gridline K i ∧ gridline K j ≤ q) := by
  let i := min (Cuts.len n) (⌈p⌉₊-K)
  let j := min (Cuts.len n) (⌊q⌋₊-K)
  have hi : i ≤ Cuts.len n := min_le_left _ _
  have hj : j ≤ Cuts.len n := min_le_left _ _
  have h1 := Nat.le_ceil p
  have h2 := Nat.ceil_lt_add_one hp
  have h3 := Nat.floor_le (hp.trans hpq)
  have h4 := Nat.lt_floor_add_one q
  have hu : |gridline K i - (⌈p⌉₊:ℝ)| ≤ (K:ℝ)+1 := clip_grid (by linarith)
  have hv : |gridline K j - (⌊q⌋₊:ℝ)| ≤ (K:ℝ)+1 := clip_grid (by linarith)
  rw [abs_le] at hu hv
  refine ⟨i,j,hi,hj,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,fun hij => ?_⟩
  constructor
  · apply h1.trans
    unfold gridline
    exact_mod_cast (show ⌈p⌉₊ ≤ K+i by unfold i at *;omega)
  · apply le_trans _ h3
    unfold gridline
    exact_mod_cast (show K+j ≤ ⌊q⌋₊ by unfold j at *;omega)

theorem bounded_piece (hf : ∀ u, |f u| ≤ A) (p q : ℝ) :
    |∫ t in p..q, f t| ≤ A*|q-p| := by
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=p) (b:=q) (f:=f) (C:=A) (fun t _ => (Real.norm_eq_abs _).le.trans (hf t))

theorem clipped_mass (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2*radius n K) (side : Bool) :
    ∃ i l : ℕ, i+l ≤ Cuts.len n ∧ (l:ℝ) ≤ q-p ∧ (0 < l → (↑(i+l-1:ℕ):ℝ) ≤ q) ∧
    |(∫ u in p..q, inward n K side w u) - Cuts.mass (Cuts.face (Cuts.len n) side w) i l| ≤
        2*A*((K:ℝ)+2) := by
  obtain ⟨i,j,hi,hj,hl,hr,hh⟩ := clip_pair hp hpq hq
  have hf := inward_bound ha hw K side
  have hu := interval_inward ha hw K side
  by_cases hij : i < j
  · obtain ⟨hl',hr'⟩ := hh hij
    have ht := Nat.add_sub_of_le hij.le
    refine ⟨i,j-i,by omega,?_,?_,?_⟩
    · unfold gridline at hl' hr'
      rw [Nat.cast_sub hij.le];linarith
    · intro h
      rw [ht]
      exact le_trans (by exact_mod_cast Nat.sub_le j 1 : (↑(j-1:ℕ):ℝ) ≤ j)
        ((le_add_of_nonneg_left (by positivity)).trans hr')
    · rw [←inward_mass ha hw (show i+(j-i) ≤ Cuts.len n by omega) K side,ht,
        ←intervalIntegral.integral_add_adjacent_intervals (hu p (gridline K i)) (hu _ q),
        ←intervalIntegral.integral_add_adjacent_intervals (hu (gridline K i) (gridline K j)) (hu _ q)]
      have h1 := (bounded_piece hf p (gridline K i)).trans (mul_le_mul_of_nonneg_left hl ha)
      rw [abs_sub_comm] at hr
      have h2 := (bounded_piece hf (gridline K j) q).trans (mul_le_mul_of_nonneg_left hr ha)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith only [h1,h2]
  · refine ⟨0,0,by simp,by simpa using hpq,by simp,?_⟩
    simp only [Cuts.mass,add_zero,Ico_self,sum_empty,sub_zero]
    have ht := grid_le (not_lt.mp hij) K
    apply (bounded_piece hf p q).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hpq),mul_comm 2 A,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    rw [abs_le] at hl hr
    linarith

end Mimics.Endpoint
