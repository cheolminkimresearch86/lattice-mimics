module

public import Mimics.Subsample
public import Mimics.CycleLimit

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Thin
variable {ι : Type} [DecidableEq ι]

open Filter Topology Mimics.Cycle
variable {M L t : ℕ → ℕ} {a p : ℝ}

omit [DecidableEq ι] in
theorem top_of_ratio (hm : Tendsto M atTop atTop) (ha : 0 < a)
    (hr : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a)) :
    Tendsto L atTop atTop := by
  have ht : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hl : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
    apply (ht.atTop_mul_pos ha hr).congr'
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel₀ _ (by positivity)
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hl.eventually (eventually_ge_atTop (k:ℝ))] with n hn
  exact_mod_cast hn

omit [DecidableEq ι] in
theorem ratio_limit (hl : Tendsto L atTop atTop) (hp : 0 < p)
    (hr : Tendsto (fun n => t n / (L n : ℝ)) atTop (𝓝 p)) (k : ℕ) :
    Tendsto (fun n => ratio (L n) (t n) k) atTop (𝓝 (p^k)) := by
  have ht := top_of_ratio hl hp hr
  have hu : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    have hd := hu.const_div_atTop (k:ℝ)
    have hs := (hr.sub hd).div ((tendsto_const_nhds (x := (1:ℝ))).sub hd)
      (by norm_num : (1:ℝ)-0 ≠ 0)
    rw [sub_zero,sub_zero,div_one] at hs
    rw [pow_succ]
    apply (ih.mul hs).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop k),hl.eventually (eventually_gt_atTop k)]
      with n h1 h2
    have he : (L n : ℝ) ≠ 0 := by exact_mod_cast (show L n ≠ 0 by omega)
    simp only [Pi.div_apply,ratio,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h1.le,
      Nat.cast_sub h2.le]
    rw [←sub_div,show (1:ℝ) - k/(L n:ℝ) = (L n - (k:ℝ))/L n by field_simp,
      div_div_div_cancel_right₀ he,div_mul_div_comm]
    ring

def dist (m l r : ℕ) := subsample (prob m l) r

omit [DecidableEq ι] in
theorem fixed_dist {m l r : ℕ} (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) :
    Fixed (dist m l r) r :=
  fixed_subsample (L := l) (by simpa [prob] using fixed_projection (fourier_orthogonal hl hm)) ht

def finiteHit {m : ℕ} (hm : 0 < m) (l r : ℕ) (I : Finset ℤ) : ℝ :=
  ∑ S with I.image (residue hm) ⊆ S, dist m l r S

omit [DecidableEq ι] in
theorem hit_limit (ha : 0 < a) (hp : 0 < p)
    (hM : ∀ n, 0 < M n) (hL : ∀ n, L n ≤ M n) (ht : ∀ n, t n ≤ L n)
    (hm : Tendsto M atTop atTop)
    (hl : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a))
    (hr : Tendsto (fun n => t n / (L n : ℝ)) atTop (𝓝 p)) (I : Finset ℤ) :
    Tendsto (fun n => finiteHit (hM n) (L n) (t n) I) atTop
      (𝓝 (p^I.card * Matrix.det (fun i j : I => Kernel a i.val j.val))) := by
  have hu : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hb : ∀ᶠ n in atTop, ∀ i j : I, |(i.val : ℝ) - j.val| < (M n : ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hu.eventually (eventually_gt_atTop _)
  apply ((ratio_limit (top_of_ratio hm ha hl) hp hr I.card).mul
    (inc_limit ha hM hL hm hl I)).congr'
  filter_upwards [hb] with n hn
  have h : Fixed (prob (M n) (L n)) (L n) := by
    simpa [prob] using fixed_projection (fourier_orthogonal (hL n) (hM n))
  have he : Set.InjOn (residue (hM n)) I :=
    fun i hi j hj e => residue_inj _ (hn ⟨i,hi⟩ ⟨j,hj⟩) e
  rw [finiteHit,dist,exact_inclusion h (ht n),card_image_of_injOn he]
  rfl

end Mimics.Thin
