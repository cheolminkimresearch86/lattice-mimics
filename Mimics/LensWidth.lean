module

public import Mimics.WindowPower

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Real Work2 Work2.Cutoffs
variable {n p t : ℕ} {x y u b : ℝ}
open scoped ContDiff FourierTransform
open Hole
variable {a d r : ℝ} {f : ℝ → ℂ}

def SpanR (d : ℝ) (g : ℝ → ℝ) := Width d (fun x => (g x:ℂ))

variable {g h v : ℝ → ℝ}

theorem SpanR.sub (hg : SpanR d g) (hh : SpanR d h) : SpanR d (fun x => g x-h x) := by
  simpa only [SpanR,Complex.ofReal_sub] using Width.sub hg hh

theorem SpanR.scale (hg : SpanR d g) (a : ℝ) : SpanR d (fun x => a*g x) := by
  simpa only [SpanR,Complex.ofReal_mul] using Width.scale hg (a:ℂ)

theorem SpanR.coord (hg : SpanR d g) : SpanR d (fun x => x*g x) := by
  simpa only [SpanR,Complex.ofReal_mul] using Width.coord hg

theorem SpanR.add (hg : SpanR d g) (hh : SpanR d h) : SpanR d (fun x => g x+h x) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using hg.sub (hh.scale (-1))

theorem SpanR.lens_mul (hg : SpanR d g) (a y : ℝ) : SpanR d (fun x => lens y (x/a)*g x) := by
  refine Eq.mp (congrArg (SpanR d) ?_) ((hg.scale (1+y^2/8)).sub (hg.coord.coord.scale (1/(8*a^2))))
  funext x
  simp only [lens,div_eq_mul_inv,mul_inv_rev]
  ring

theorem cheb_span (hg : SpanR d g)
    (hv : ∀ f, SpanR d f → SpanR d (fun x => v x*f x)) (p : ℕ) :
    SpanR d (fun x => cheb p (v x)*g x) ∧ SpanR d (fun x => auxC p (v x)*g x) := by
  induction p with
  | zero =>
    change SpanR d (fun x => 1*g x) ∧ SpanR d (fun x => 0*g x)
    exact ⟨hg.scale 1,hg.scale 0⟩
  | succ p ih =>
    obtain ⟨hc,hs⟩ := ih
    constructor
    · refine Eq.mp (congrArg (SpanR d) ?_) ((hv _ hc).add ((hv _ (hv _ hs)).sub hs))
      funext x
      rw [cheb_step]
      ring
    · refine Eq.mp (congrArg (SpanR d) ?_) (hc.add (hv _ hs))
      funext x
      rw [aux_step]
      ring

theorem SpanR.cheb_sq (hg : SpanR d g) (a y : ℝ) (p : ℕ) :
    SpanR d (fun x => cheb p (lens y (x/a))^2*g x) := by
  have hx (f) (hf : SpanR d f) := hf.lens_mul a y
  let v := fun x : ℝ => lens y (x/a)
  have hh := (cheb_span (v:=v) hg hx p).1
  simpa only [v,sq,mul_assoc] using (cheb_span (v:=v) hh hx p).1

end Mimics.Pattern
