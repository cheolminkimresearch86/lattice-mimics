module

public import Mimics.TraceTransfer
public import Mimics.UniformMoment

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open Work2 Work2.Arithmetic Work2.Cutoffs Work2.W8
variable {r : ℕ} {X : Measure Config}

theorem narrow (h : KLaw X) (hr : 0 < r) : AtOrder (1/(r:ℝ)) X r := by
  refine fun F hf => h.2 r hr F (fun ξ hξ => Or.inr ?_)
  have hu := sum_le_sum (s:=univ) fun i _ => (hf.2 _ hξ i).le
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self
    (by positivity : (r:ℝ) ≠ 0)] at hu
  exact hu.trans_lt one_lt_two

theorem narrow_pos (hr : 0 < r) : 0 < 1/(r:ℝ) := by positivity

theorem full_order (h : KLaw X) (hr : 0 < r) (F : Test r) :
    (∀ᵐ C ∂X, Summable (fun l : Fin r ↪ C.Label => F (fun i => (l i).1))) ∧
    Integrable (fun C => C.factorialSum F) X := by
  let _ := h.1
  exact ⟨(ae_all_orders (narrow_pos hr) hr (narrow h hr)).mono (fun _ hh => hh r F),
    factorial_integrable (narrow_pos hr) hr (narrow h hr) F⟩

theorem order_envelope (hr : 0 < r) {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 2*R < m) :
    ∃ g : Envelope (1/(r:ℝ)) R, g.mass ≤ (4*(m:ℝ))*r := by
  have hp : 0 < m*r := Nat.mul_pos hm hr
  have he : 2*R < ((m*r:ℕ):ℝ) := by
    push_cast
    exact hR.trans_le (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr))
  have hd : 51/(100*((m*r:ℕ):ℝ)) < 1/(r:ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith [show (0:ℝ) < r by positivity]
  let g : Envelope (1/(r:ℝ)) R :=
    ⟨momentMajorant (m*r) hp, momentWeight (m*r), momentMajorant_apply (m*r) hp,
     momentWeight_nonneg (m*r),fun _ hx => momentWeight_wide (m*r) hp (by linarith),
     _,hd,momentMajorant_band (m*r) hp⟩
  refine ⟨g,?_⟩
  rw [g.mass_eq]
  have hi := momentWeight_integral (m*r) hp
  simpa only [Nat.cast_mul,mul_assoc] using hi

theorem local_power (h : KLaw X) (s t : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      Integrable (fun C => (C.realCount (Set.Icc s t))^n) X ∧
      (∫ C, (C.realCount (Set.Icc s t))^n ∂X) ≤ 2 * (A*n)^n ∧
      Integrable (falling s t n) X ∧ (∫ C, falling s t n C ∂X) ≤ (A*n)^n := by
  let _ := h.1
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2*(t-s)) 0)
  obtain ⟨hw,hm⟩ := max_lt_iff.mp hm
  have hp : 0 < m := by exact_mod_cast hm
  let A := 8*(m:ℝ)
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hp
  refine ⟨A,by unfold A;positivity,fun n hn => ?_⟩
  obtain ⟨g,hg⟩ := order_envelope hn hp hw
  obtain ⟨hi,ho⟩ := ordinary_moment hn (narrow h hn) g s t le_rfl
  obtain ⟨hi',hf⟩ := factorial_moment hn (narrow h hn) g s t le_rfl
  have h1 : 2*(n:ℝ) ≤ A*n := mul_le_mul_of_nonneg_right (by unfold A;linarith) (Nat.cast_nonneg _)
  have h2 : 2*g.mass ≤ A*n := by unfold A;linarith
  refine ⟨hi,ho.trans ?_,hi',hf.trans (pow_le_pow_left₀ g.mass_nn (by linarith [g.mass_nn]) _)⟩
  rw [momentCap,←mul_pow,two_mul ((A*n)^n)]
  exact add_le_add (pow_le_pow_left₀ (by positivity) h1 _)
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) g.mass_nn) h2 _)

end Mimics.HalfTest
