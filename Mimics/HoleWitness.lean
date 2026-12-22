module

public import Mimics.HoleEnergy
public import Mimics.HoleSplit

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform
open Work2.Cutoffs
variable {B L : ℝ}

theorem Width.affine {R : ℝ} {f : ℝ → ℂ} (h : Width R f) (c : ℝ) :
    Width R (fun x => ((x-c : ℝ):ℂ) * f x) := by
  convert h.coord.sub (h.scale (c:ℂ)) using 1
  funext x
  push_cast
  ring

end Mimics.Hole

namespace Mimics.Hole.Split
open Work2 Work2.Cutoffs Real
variable {B L : ℝ} (p : Split B L)

def margin := (L-p.s)/2

def u (x : ℝ) : ℂ := ((sineKernel (p.d*(x-p.s)) * strand p.d p.s 2 p.k x : ℝ) : ℂ)

def g (e x : ℝ) : ℝ :=
  (π*p.d)^2 * ((x+p.margin)*(x-(p.s+p.margin))) *
    (sineKernel (p.d*x)^2 * chi (e*x)) * strand p.d p.s (2+p.k) p.l x ^ 2

theorem u_mem : PW p.u := by
  have h := strand_vector p.hd p.s 2 p.k 0 (by rw [abs_zero];linarith [p.vector])
  unfold u
  simpa only [modulation, mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    using h

theorem g_band {e : ℝ} (he : 0 < e) :
    Width (p.d+e+p.l*p.d) (fun x => (p.g e x : ℂ)) := by
  have h := (((taper_width p.hd he).affine (p.s+p.margin)).affine (-p.margin)).scale
    (((π*p.d)^2 : ℝ):ℂ)
  have hw := Width.strand_sq p.hd h p.s (2+p.k) p.l
  convert hw using 1
  funext x
  unfold g
  push_cast
  ring

theorem g_off (e x : ℝ) (hx : x ∉ Set.Ioo (-p.margin) (p.s+p.margin)) : 0 ≤ p.g e x := by
  have h : 0 ≤ (x+p.margin)*(x-(p.s+p.margin)) := by
    simp only [Set.mem_Ioo,not_and_or,not_lt] at hx
    have := p.gap
    have := p.hs
    unfold margin at *
    rcases hx with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h)
    (mul_nonneg (sq_nonneg _) (chi_nonneg _))) (sq_nonneg _)

theorem g_energy (e x : ℝ) :
    p.g e x * ‖p.u x‖^2 =
      weight p.d p.s (p.k+p.l) p.margin x * chi (e*x) := by
  rw [g,u,Complex.norm_real,Real.norm_eq_abs,sq_abs,weight,drift,mass,strand_join]
  ring

theorem choose :
    ∃ e : ℝ, 0 < e ∧ p.d+e+p.l*p.d < B ∧ energy (p.g e) p.u < 0 := by
  have hδ : 0 < p.margin := half_pos (sub_pos.mpr p.gap)
  have ht := cutoff_limit (weight_int p.hd p.s (p.k+p.l) p.margin)
  have hn := ht.eventually (gt_mem_nhds (weight_neg p.hd p.hs p.period hδ))
  have hu : 0 < B-(p.d+p.l*p.d) := by linarith [p.test]
  have hv := (hn.and (gt_mem_nhds hu)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨e,⟨he,he'⟩,hp⟩ := (hv.and self_mem_nhdsWithin).exists
  refine ⟨e,hp,by linarith,?_⟩
  simp_rw [energy,g_energy]
  exact he

end Split


end Mimics.Hole
