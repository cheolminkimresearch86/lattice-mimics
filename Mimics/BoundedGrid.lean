module

public import Mimics.LiftSlots

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}

def coding (h : ∀ i, N i ≤ 2) (l : Fin r ↪ GridLabels N) : Sites r × (Fin r → Fin 2) :=
  (SitePattern N l,fun i => Fin.castLE (h _) (l i).2)

theorem coding_inj (h : ∀ i, N i ≤ 2) : Function.Injective (coding (r:=r) h) := by
  intro l m he
  apply Function.Embedding.ext
  intro i
  have hi : (l i).1 = (m i).1 := congrFun (congrArg Prod.fst he) i
  apply Sigma.ext hi
  apply (Fin.heq_ext_iff (congrArg N hi)).mpr
  exact congrArg Fin.val (congrFun (congrArg Prod.snd he) i)

theorem mult_cap (h : ∀ i, N i ≤ 2) (u : Sites r) : multiplicity N u ≤ 2^r := by
  let e (p : {l : Fin r ↪ GridLabels N // SitePattern N l = u}) := (coding h p.val).2
  have hi : Function.Injective e := by
    intro l m he
    exact Subtype.ext (coding_inj h (Prod.ext (l.property.trans m.property.symm) he))
  have ht := Nat.card_le_card_of_injective e hi
  rw [pattern_card] at ht
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,multiplicity] using ht

theorem bounded_series (ha : 0 < a) (θ : ℝ) (F : SchwartzMap (Coordinates r) ℂ)
    (h : ∀ i, N i ≤ 2) :
    Summable (fun l : Fin r ↪ (grid ha θ N).Label => F (fun i => (l i).1)) := by
  let e := (Equiv.refl (Fin r)).embeddingCongr (labelEquiv ha θ N)
  apply e.summable_iff.mp
  have ht := (summable_grid ha θ F).norm.mul_of_nonneg
    (hasSum_fintype (fun _ : Fin r → Fin 2 => (1:ℝ))).summable (fun _ => norm_nonneg _) (fun _ => zero_le_one)
  refine Summable.of_norm_bounded (ht.comp_injective (coding_inj (r:=r) h)) (fun l => ?_)
  change ‖F (Sampling.loc a θ (SitePattern N l))‖ ≤ ‖F (Sampling.loc a θ (SitePattern N l))‖ * 1
  rw [mul_one]

theorem mult_cont (u : Sites r) : Continuous (fun N : Counts => (multiplicity N u:ℝ)) := by
  unfold multiplicity
  simp only [Nat.cast_prod]
  exact continuous_finsetProd _ fun i _ =>
    (continuous_of_discreteTopology (f:=fun n : ℕ =>
      (n.descFactorial (Nat.card {k // u k = i.val}):ℝ))).comp (continuous_apply i.val)

theorem mult_lift (h : StrongCircle M L H c w) {z : Fin L → Fin M} (hz : w z ≠ 0)
    (j : Fin M) (u : Sites r) (hu : ∀ i k, |(u i:ℝ)-u k| < M) :
    choices z (fun i => Thin.rotation h.grid (u i) j) =
    multiplicity (readPath (periodic3 h.grid (z,j))) u := by
  let q : ℤ → Fin M := fun i => Thin.rotation h.grid i j
  have hi (i k) (he : q (u i) = q (u k)) : u i = u k := by
    have hh := (residue_eq h.grid _ _).mp he
    rw [add_sub_add_left_eq_sub] at hh
    exact residue_inj h.grid (hu i k) ((residue_eq h.grid _ _).mpr hh)
  have he : readPath (periodic3 h.grid (z,j)) = occ z ∘ q := funext (read_lift h hz j)
  rw [he]
  exact choices_local z q u hi

end Mimics.Quad
