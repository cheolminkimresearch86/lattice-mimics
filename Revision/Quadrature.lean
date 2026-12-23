module
public import Revision.Frame
public import Mimics.GoodTargets
@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels FiniteLaw
variable {M t s H : ℕ} {x : Fin t → Fin M} {V : (Fin t → Fin M) → Fin M → ℝ}
set_option maxHeartbeats 1400000

theorem null_fiber (hm : 0 < M) (hl : t+s ≤ M) (hv : Rule H s x (V x))
    (hx : ordered (prob M (t+s)) x = 0) (y : Fin s → Fin M) : joint V x y = 0 := by
  apply le_antisymm _ (joint_nn x hv.nn y)
  rw [← hx, ← target_marginal hm hl hv]
  exact single_le_sum (f := joint V x) (fun u _ => joint_nn x hv.nn u) (mem_univ y)

/-- One normalized polynomial basis serves before and after the perturbation. -/
theorem source_determinants (hm : 0 < M) (hl : t+s ≤ M) (hv : Rule H s x (V x))
    (hx : 0 < ordered (prob M (t+s)) x) :
    ∃ A : Matrix (Fin s) (Fin s) ℂ, IsUnit A ∧
      let F := frame (gate x) (poly A)
      let G := frame (amp (V x)) (poly A)
      Fᴴ * F = 1 ∧ Gᴴ * G = 1 ∧
      (∀ y, cond s base x y = ‖(F.submatrix y id).det‖^2 / s.factorial) ∧
      (∀ y, cond s V x y = ‖(G.submatrix y id).det‖^2 / s.factorial) ∧
      (∑ y, cond s V x y = 1) ∧
      ∀ m : Fin s → ℤ, (∀ i, |m i| ≤ H) →
        ∑ y, (cond s V x y : ℂ) * test m y = ∑ y, (cond s base x y : ℂ) * test m y := by
  obtain ⟨A,hA,ho⟩ := frame_exists hm hl hx
  have hn := frame_transfer (gate x) A hv.exactness hv.nn ho
  obtain ⟨_,ht,_,he⟩ := conditional_law hm hl hv hx
  refine ⟨A,hA,ho,hn,?_,?_,ht,he⟩
  · intro y
    rw [cond,conditional_frame (V := base) hm hl (unchanged H s x) ho,
      mul_div_cancel_left₀ _ hx.ne',← full_density ho,poly_density ho,
      poly_density (frame_transfer (gate x) A (unchanged H s x).exactness (unchanged H s x).nn ho),
      amp_sq (unchanged H s x).nn]
    rfl
  · intro y
    rw [cond,conditional_frame hm hl hv ho,mul_div_cancel_left₀ _ hx.ne',full_density hn]

theorem lemma_5_1_labels (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x)) :
    (∀ x (y : Fin s → Fin M), 0 ≤ joint V x y) ∧
    (∑ x, ∑ y : Fin s → Fin M, joint V x y = 1) ∧
    (∀ T, (∑ x with sitesOf x = T, ∑ y : Fin s → Fin M, joint V x y) =
      Thin.dist M (t+s) t T) ∧
    (∀ x (y : Fin s → Fin M), (¬Function.Injective x ∨ ¬Function.Injective y) →
      joint V x y = 0) ∧
    ∀ m : Fin (t+s) → ℤ, (∀ i, |m i| ≤ H) →
      (∑ x, ∑ y : Fin s → Fin M, (joint V x y : ℂ) * test m (Fin.append x y)) =
       ∑ z, (ordered (prob M (t+s)) z : ℂ) * test m z := by
  refine ⟨fun x => joint_nn x (hv x).nn, joint_norm hm hl hv, target_set_law hm hl hv,
    ?_,all_modes hm hl hv⟩
  intro x y h
  by_contra hn
  exact h.elim (fun e => e (joint_simple x y hn).1) (fun e => e (joint_simple x y hn).2)

open Thin Frequency MeasureTheory Filter Topology
theorem lemma_5_2_fixed_margin {a B : ℝ} {P : Measure Counts}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < B) (hp : Sampled a P) (h : a*B < threshold P) :
    ∃ p β γ r, Reserved a B p β γ r ∧ ∀ δ : ℝ, 0 < δ →
      ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ i : ℕ in atTop, avg (size a (i+1)) (i+1) (kept p (i+1))
       (fun T => ((T \ centers (i+1) (kept p (i+1)) β A T).card:ℝ)) ≤ δ * size a (i+1) := by
  obtain ⟨_,_,p,β,γ,r,hr⟩ := reserve ha ha' hb hp h
  exact ⟨p,β,γ,r,hr,fun _ hd => good_reserved ⟨ha,ha'⟩ hr hd⟩
end Mimics.Quad
