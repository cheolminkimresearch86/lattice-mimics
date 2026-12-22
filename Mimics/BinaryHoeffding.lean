module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Real
omit [DecidableEq ι] in
theorem max_zero {f d : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t)
    (hd : Antitone d) (hz : d 0 = 0) (t : ℝ) : f t ≤ f 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  rcases lt_trichotomy t 0 with h|h|h
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn (fun y _ => hf y)
    have hn := hd hx.2.le
    rw [he,hz,le_div_iff₀ (sub_pos.mpr h)] at hn
    linarith
  · rw [h]
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d h hc.continuousOn (fun y _ => hf y)
    have hn := hd hx.1.le
    rw [he,hz,div_le_iff₀ (sub_pos.mpr h)] at hn
    linarith

omit [DecidableEq ι] in
theorem tilt {p q x y c : ℝ} (hp : 0 < p) (hq : 0 < q) (h : |x-y| ≤ 2*c) :
    ((p*x^2+q*y^2)*(p+q) - (p*x+q*y)*(p*x+q*y))/(p+q)^2 ≤ c^2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rw [div_le_iff₀ (by positivity)]
  have h3 : (x-y)^2 ≤ 4*c^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  linarith [mul_le_mul_of_nonneg_left h3 (mul_pos hp hq).le,
    sq_nonneg (c*(p-q))]

omit [DecidableEq ι] in
theorem binary_mgf {p q x y c : ℝ} (hp : 0 < p) (hq : 0 < q) (h : |x-y| ≤ 2*c)
    (t : ℝ) : p*exp (t*x) + q*exp (t*y) ≤
      (p+q) * exp (t*((p*x+q*y)/(p+q)) + t^2*c^2/2) := by
  let m := (p*x+q*y)/(p+q)
  let g (u : ℝ) := p*exp (u*x) + q*exp (u*y)
  let v (u : ℝ) := p*exp (u*x)*x + q*exp (u*y)*y
  let a (u : ℝ) := p*exp (u*x)*x^2 + q*exp (u*y)*y^2
  let d (u : ℝ) := v u / g u - (m + u*c^2)
  let f (u : ℝ) := log (g u) - (u*m + u^2*c^2/2)
  have hg (u) : 0 < g u := by unfold g; positivity
  have e (u x p : ℝ) : HasDerivAt (fun z => p*exp (z*x)) (p*exp (u*x)*x) u := by
    simpa [mul_assoc] using (((hasDerivAt_id' u).mul_const x).exp.const_mul p)
  have dg (u) : HasDerivAt g (v u) u := (e u x p).add (e u y q)
  have dv (u) : HasDerivAt v (a u) u := by
    convert ((e u x p).mul_const x).add ((e u y q).mul_const y) using 1
    unfold a
    ring
  have dd (u) : HasDerivAt d
      ((a u*g u-v u*v u)/(g u)^2-c^2) u := by
    have he : HasDerivAt (fun z => m + z*c^2) (c^2) u := by
      simpa using ((hasDerivAt_id' u).mul_const (c^2)).const_add m
    exact ((dv u).div (dg u) (hg u).ne').sub he
  have hd : Antitone d := by
    apply antitone_of_hasDerivAt_nonpos dd
    intro u
    exact sub_nonpos.mpr (tilt (mul_pos hp (exp_pos (u*x))) (mul_pos hq (exp_pos (u*y))) h)
  have df (u) : HasDerivAt f (d u) u := by
    have he : HasDerivAt (fun z => z*m + z^2*c^2/2) (m+u*c^2) u := by
      convert ((hasDerivAt_id' u).mul_const m).add
        ((((hasDerivAt_id' u).pow 2).mul_const (c^2)).div_const 2) using 1
      norm_num
      ring
    exact ((dg u).log (hg u).ne').sub he
  have ht := max_zero df hd (by simp [d,v,g,m]) t
  have hl : log (g t) ≤ log (p+q) + (t*m + t^2*c^2/2) := by
    simpa [f,g,sub_le_iff_le_add] using ht
  have he := (log_le_iff_le_exp (hg t)).mp hl
  rw [exp_add,exp_log (add_pos hp hq)] at he
  exact he

end Mimics.Cover
