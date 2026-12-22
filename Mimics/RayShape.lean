module

public import Mimics.RaySine

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t r k : ℕ} {x y d q B : ℝ}


theorem sn_exact (hx : 0 < x) (hu : x < M) : sn M x = sin (angle M x) :=
  abs_of_pos (angle_pos hx hu)

theorem ratio_order (hd : 0 < d) (ht : d < M)
    (hx : 0 < x) (hy : y < M) (h : x < y) :
    sin (angle M (x-d)) * sn M y ≤ sin (angle M (y-d)) * sn M x := by
  rw [sn_exact hx (h.trans hy),sn_exact (hx.trans h) hy]
  have ha (u v : ℝ) : angle M (u-v) = angle M u - angle M v := by unfold angle;ring
  have he : 0 < sin (angle M d) * sin (angle M (y-x)) :=
    mul_pos (angle_pos hd ht) (angle_pos (by linarith) (by linarith))
  rw [ha,Real.sin_sub] at he
  rw [ha,ha,Real.sin_sub,Real.sin_sub]
  linarith

theorem ray_before (hd : 0 < d) (ht : d < M) (hx : 0 < x) (hy : y < d) (h : x < y) :
    ray M d y ≤ ray M d x := by
  have hy' := hx.trans h
  have hu := hy.trans ht
  have he (z : ℝ) (h1 : 0 < z) (h2 : z < d) :
      sn M (z-d) = -sin (angle M (z-d)) ∧ 0 < sn M (z-d) :=
    ⟨abs_of_neg (angle_neg (by linarith) (by linarith)),
      abs_pos.mpr (angle_neg (by linarith) (by linarith)).ne⟩
  have hh (z : ℝ) (h1 : 0 < z) (h2 : z < M) : 0 < sn M z :=
    abs_pos.mpr (angle_pos h1 h2).ne'
  obtain ⟨h1,h2⟩ := he x hx (h.trans hy)
  obtain ⟨h3,h4⟩ := he y hy' hy
  have h5 := hh x hx (h.trans hu)
  have h6 := hh y hy' hu
  rw [ray,ite_eq_right (by grind : ¬(y=0 ∨ y=d)),ray,ite_eq_right (by grind : ¬(x=0 ∨ x=d)),
    ← log_div h4.ne' h6.ne',← log_div h2.ne' h5.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ h6 h5,h1,h3]
  linarith [ratio_order hd ht hx hu h]

theorem ray_after (hd : 0 < d) (ht : d < M) (hx : d < x) (hy : y < M) (h : x < y) :
    ray M d x ≤ ray M d y := by
  have hh (z : ℝ) (h1 : 0 < z) (h2 : z < M) : 0 < sn M z :=
    abs_pos.mpr (angle_pos h1 h2).ne'
  have h1 := hh x (hd.trans hx) (h.trans hy)
  have h2 := hh y (by linarith) hy
  have h3 := hh (x-d) (by linarith) (by linarith)
  have h4 := hh (y-d) (by linarith) (by linarith)
  rw [ray,ite_eq_right (by grind : ¬(x=0 ∨ x=d)),ray,ite_eq_right (by grind : ¬(y=0 ∨ y=d)),
    ← log_div h3.ne' h1.ne',← log_div h4.ne' h2.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ h1 h2,sn_exact (show 0 < x-d by linarith) (by linarith),
    sn_exact (show 0 < y-d by linarith) (by linarith)]
  exact ratio_order hd ht (hd.trans hx) hy h

def bucket (d x : ℝ) : ℕ := if x = 0 then 0 else if x < d then 1 else if x = d then 2 else 3
def chart (M : ℕ) (B d x : ℝ) :=
  gaugeVar B (bucket d x) (decide (d < x)) (ray M d x)

theorem chart_bound (hb : 0 ≤ B) (h : |ray M d x| ≤ B) : |chart M B d x| ≤ 13*B :=
  gaugeVar_bound hb (by unfold bucket;split_ifs <;> decide) h _

theorem chart_step (hb : 0 ≤ B) (hd : 0 < d) (ht : d < M)
    (hx : 0 ≤ x) (h : x < y) (hy : y < M) (h1 : |ray M d x| ≤ B)
    (h2 : |ray M d y| ≤ B) :
    |ray M d x - ray M d y| ≤ chart M B d y - chart M B d x := by
  by_cases he : bucket d x < bucket d y
  · exact gaugeVar_step hb he h1 h2 _ _
  have hh : (0 < x ∧ y < d) ∨ d < x := by unfold bucket at he;split_ifs at he <;> grind
  rcases hh with ⟨hp,hq⟩|hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (ray_before hd ht hp hq h))]
    have hz := h.trans hq
    simp [chart,bucket,hp.ne',(hp.trans h).ne',hz,hq,not_lt.mpr hz.le,not_lt.mpr hq.le,gaugeVar]
  · rw [abs_of_nonpos (sub_nonpos.mpr (ray_after hd ht hu hy h))]
    have hv := hu.trans h
    simp [chart,bucket,(hd.trans hu).ne',(hd.trans hv).ne',hu,hv,hu.ne',hv.ne',
      not_lt.mpr hu.le,not_lt.mpr hv.le,gaugeVar]

end Mimics.Quad
