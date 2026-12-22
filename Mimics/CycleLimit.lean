module

public import Mimics.CycleSites
public import Mimics.Targets
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
/-! Fixed-displacement convergence, then convergence for each finite event.
The limit is expressed using the unchanged L1 kernel, including d = 0. -/
noncomputable section
open Filter Topology Real Matrix
namespace Mimics.Cycle

theorem sinc_work (x : ℝ) : Real.sinc (π * x) = Work2.sineKernel x := by
  by_cases he : x = 0
  · simp [he]
  · rw [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' he), Work2.sineKernel_of_ne_zero he]

theorem central_limit {M L : ℕ → ℕ} {a : ℝ} (hm : Tendsto M atTop atTop)
    (ha : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a)) (d : ℝ) :
    Tendsto (fun n => central (M n) (L n) d) atTop (𝓝 (a * Work2.sineKernel (a * d))) := by
  have hr : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hd : Tendsto (fun n => sinc (angle (M n) d)) atTop (𝓝 1) := by
    rw [← Real.sinc_zero]
    exact (continuous_sinc.tendsto _).comp (hr.const_div_atTop (π * d))
  have hn := (continuous_sinc.tendsto _).comp ((ha.mul_const d).const_mul π)
  rw [← sinc_work, ← div_one (a * _)]
  exact (ha.mul hn).div hd one_ne_zero

theorem det_limit {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℕ → Matrix ι ι ℝ}
    {B : Matrix ι ι ℝ} (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) :
    Tendsto (fun n => (A n).det) atTop (𝓝 B.det) := by
  have he : Tendsto A atTop (𝓝 B) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => h i j
  exact (continuous_id.matrix_det.tendsto B).comp he

theorem inc_limit {M L : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hp : ∀ n, 0 < M n) (hl : ∀ n, L n ≤ M n) (hm : Tendsto M atTop atTop)
    (hr : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a)) (I : Finset ℤ) :
    Tendsto (fun n => inc (hp n) (L n) I) atTop
      (𝓝 (Matrix.det (fun i j : I => Kernel a i.val j.val))) := by
  have hu : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hb : ∀ᶠ n in atTop, ∀ i j : I, |(i.val : ℝ) - j.val| < (M n : ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hu.eventually (eventually_gt_atTop _)
  let A := fun n => Matrix.of fun i j : I => central (M n) (L n) (i.val - (j.val : ℝ))
  have he : Tendsto (fun n => (A n).det) atTop (𝓝 (Matrix.det (fun i j : I => Kernel a i.val j.val))) :=
    det_limit (A := A) (B := Matrix.of fun i j : I => Kernel a i.val j.val)
      (fun i j => central_limit hm hr _)
  apply he.congr'
  filter_upwards [hb, hr.eventually_const_lt ha] with n hn hpos
  have hl' : 0 < L n := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  exact (inc_det (hp n) hl' (hl n) I hn).symm

def period (n : ℕ) := 2 * (n + 1)
def modes (a : ℝ) (n : ℕ) := ⌊a * period n⌋₊

theorem period_even (n : ℕ) : Even (period n) := ⟨n+1, by unfold period; omega⟩
theorem period_pos (n : ℕ) : 0 < period n := by unfold period; omega
theorem period_top : Tendsto period atTop atTop :=
  tendsto_atTop_mono (f := id) (by intro n; unfold period; simp; omega) tendsto_id

theorem modes_lt {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) : modes a n < period n := by
  have hp : 0 < (period n : ℝ) := by exact_mod_cast period_pos n
  have h := (Nat.floor_le (mul_nonneg ha.1.le hp.le)).trans_lt (mul_lt_of_lt_one_left hp ha.2)
  exact_mod_cast h

theorem modes_ratio {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => modes a n / (period n : ℝ)) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_natCast_atTop_atTop.comp period_top)

end Mimics.Cycle
