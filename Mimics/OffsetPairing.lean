module

public import Mimics.OffsetSquare

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}

def linked (s : ℝ) (k : ℕ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  p.2^k * (f (p.1 + s*p.2) * g p.1)

theorem linked_int (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) (s : ℝ) (k : ℕ) :
    Integrable (linked s k f g) (volume.prod ν) := by
  have h0 : MemLp (fun p : ℝ × ℝ => g p.1) 2 (volume.prod ν) := by
    simpa using lift_L2 ν hg 0
  apply ((lift_L2 ν hf s).integrable_mul h0).bdd_mul
    (f := fun p : ℝ × ℝ => p.2^k) (c := 1) (by fun_prop)
  exact (Measure.quasiMeasurePreserving_snd.ae hν).mono fun _ hy => unit_pow hy _

theorem paired (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) (s : ℝ) (k : ℕ)
    {b : ℝ → ℝ} (hb : Continuous b) {C : ℝ} (hc : ∀ x, ‖b x‖ ≤ C) :
    (∫ p, b p.1 * linked s k f g p ∂(volume.prod ν)) =
      ∫ x, b x * (moment ν s k f x * g x) := by
  have hi := (linked_int hν hf hg s k).bdd_mul (f := fun p : ℝ × ℝ => b p.1) (by fun_prop)
    (ae_of_all _ (fun p => hc p.1))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [moment,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [linked]
  ring

theorem paired_shift (hν : OnUnit ν) (hf : Regular f) (hg : Regular g) (s : ℝ) (k : ℕ)
    {b : ℝ → ℝ} (hb : Continuous b) {C : ℝ} (hc : ∀ x, ‖b x‖ ≤ C) :
    (∫ p, b (p.1+s*p.2) * linked s k f g p ∂(volume.prod ν)) =
      ∫ x, b x * (moment ν (-s) k g x * f x) := by
  have hi := (linked_int hν hf hg s k).bdd_mul (f := fun p : ℝ × ℝ => b (p.1+s*p.2))
    (by fun_prop) (ae_of_all _ (fun p => hc _))
  have hj := (linked_int hν hg hf (-s) k).bdd_mul (f := fun p : ℝ × ℝ => b p.1)
    (by fun_prop) (ae_of_all _ (fun p => hc _))
  rw [← paired hν hg hf (-s) k hb hc,integral_prod_symm _ hi,integral_prod_symm _ hj]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_add_right_eq_self (fun x => b x * linked (-s) k g f (x,y)) (s*y)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [linked,neg_mul,add_neg_cancel_right]
  ring

end Mimics.Alignment
