module

public import Mimics.GoodCounts
public import Mimics.StableProjection

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


def risk (M L t : ℕ) (P : Finset (Fin M) → Prop) : ℝ := by
  classical
  exact ∑ T with P T, Thin.dist M L t T

theorem risk_mono (hw : Fixed (Thin.dist M L t) t)
    {P Q : Finset (Fin M) → Prop} (h : ∀ T, P T → Q T) :
    risk M L t P ≤ risk M L t Q := by
  classical
  unfold risk
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => hw.nn T)
  exact fun T hT => mem_filter.mpr ⟨mem_univ _, h T (mem_filter.mp hT).2⟩

theorem risk_or (hw : Fixed (Thin.dist M L t) t)
    (P Q : Finset (Fin M) → Prop) :
    risk M L t (fun T => P T ∨ Q T) ≤ risk M L t P + risk M L t Q := by
  classical
  simp only [risk,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have := hw.nn T
  by_cases hp : P T <;> by_cases hq : Q T <;> simp [hp,hq]
  linarith

theorem risk_union {ι : Type*} (hw : Fixed (Thin.dist M L t) t) (I : Finset ι)
    (P : ι → Finset (Fin M) → Prop) :
    risk M L t (fun T => ∃ i ∈ I, P i T) ≤ ∑ i ∈ I, risk M L t (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [risk]
  | @insert i I hi ih =>
    simp only [exists_mem_insert,sum_insert hi]
    exact (risk_or hw _ _).trans (add_le_add le_rfl ih)

def dev (M L t : ℕ) (f : Finset (Fin M) → ℝ) (u : ℝ) (T : Finset (Fin M)) :=
  u < |f T - avg M L t f|

theorem score_lip (c : List Bool → ℕ)
    (hc : ∀ {v w : List Bool}, v.Sublist w →
      c v ≤ c w ∧ c w ≤ c v + 2 * (w.length - v.length)) (n : ℕ) :
    Osc (fun _ => 2) (fun S => (c (Parity.read n S):ℝ)) := by
  intro S j hj
  have h := hc (read_mono (show S ⊆ insert j S from subset_insert _ _))
  rw [read_length,read_length,card_insert_of_notMem hj] at h
  have ht : c (Parity.read n (insert j S)) ≤ c (Parity.read n S)+2 := by omega
  have hp : (c (Parity.read n (insert j S)):ℝ) ≤ c (Parity.read n S)+2 := by exact_mod_cast ht
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.1))]
  linarith

theorem slab_tail (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L)
    (a : ℕ) (hn : n ≤ M) (hn' : 0 < n) (f : Finset (Fin n) → ℝ)
    (hf : Osc (fun _ => 2) f) {u : ℝ} (hu : 0 < u) :
    risk M L t (dev M L t (fun T => f (slab hm a n T)) u) ≤
      2 * exp (-(u^2)/(8*n)) := by
  have he := seg_inj hm a hn
  have hh : ∑ j, extendCost (seg hm a n) (fun _ => 2) j ^ 2 = 4*(n:ℝ) := by
    rw [cost_sum he]; simp;ring
  have h := Stable.subsample_tail (grid_fixed hm hl) ht
    (Stable.upper_projection (fourier_orthogonal hl hm)) (restrict_osc he hf)
    (by rw [hh];positivity) hu
  rw [hh,show 2*(4*(n:ℝ))=8*n by ring] at h
  exact h

theorem tail_bit (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L)
    (a : ℕ) (hn : n ≤ M) (hn' : 0 < n) {u : ℝ} (hu : 0 < u) :
    risk M L t (fun T => u < |(tally (bit T) a n:ℝ) - (n:ℝ)*t/M|) ≤
      2 * exp (-(u^2)/(8*n)) := by
  rw [← integer_mean hm hl ht a n]
  simp_rw [bit_count hm]
  exact slab_tail hm hl ht a hn hn' (fun U => (U.card:ℝ))
    (by intro S j hj; simp [card_insert_of_notMem hj]) hu

theorem tail_mark (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L)
    (a : ℕ) (hn : n ≤ M) (hn' : 0 < n) {u : ℝ} (hu : 0 < u) :
    risk M L t (fun T => u+1 < |(tally (mark T) a n:ℝ) - (n:ℝ)*cyclic M L t/M|) ≤
      2 * exp (-(u^2)/(8*n)) := by
  apply (risk_mono (fixed_dist hm hl ht)
    (Q:=dev M L t (fun T => edges T a n) u) (fun T h => ?_)).trans
  · simp_rw [edges,arc_line hm]
    exact slab_tail hm hl ht a hn hn' _ (score_lip line sublist_line n) hu
  · exact lt_of_add_lt_add_right (h.trans_le (half_error hm he hl ht a n T))

theorem tail_total (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) {u : ℝ} (hu : 0 < u) :
    risk M L t (fun T => u < |(oddCount T:ℝ) - cyclic M L t|) ≤
      2 * exp (-(u^2)/(8*M)) := by
  have h := Stable.subsample_tail (grid_fixed hm hl) ht
    (Stable.upper_projection (fourier_orthogonal hl hm)) (score_lip circuit sublist_cycle M)
    (by simp; positivity) hu
  have hh : 2 * ∑ _ : Fin M, (2:ℝ)^2 = 8*M := by simp;ring
  rw [hh] at h
  exact h

end Mimics.Quad
