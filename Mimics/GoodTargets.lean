module

public import Mimics.GoodPrefix

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


open Filter Topology
variable {K r β δ : ℝ}
open scoped Classical in
def centers (L t : ℕ) (β A : ℝ) (T : Finset (Fin M)) :=
  T.filter fun y => Good L t β A y T

theorem center_iff (L t : ℕ) (β A : ℝ) (T : Finset (Fin M)) (y : Fin M) :
    y ∈ centers L t β A T ↔ y ∈ T ∧ Good L t β A y T := by
  classical
  exact mem_filter

theorem discard (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L) (hk : 1 ≤ K)
    (β : ℝ) :
    avg M L t (fun T => ((T \ centers L t β (2*K) T).card:ℝ)) ≤
    (risk M L t (fun T => β*M < (oddCount T:ℝ)) + 8*price K) * M := by
  classical
  have hw := fixed_dist hm hl ht
  have hd (T : Finset (Fin M)) :
      ((T \ centers L t β (2*K) T).card:ℝ) ≤ ∑ y : Fin M,
        if ¬ Good L t β (2*K) y T then (1:ℝ) else 0 := by
    rw [sum_boole]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro y hy
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_univ _,fun h => h2 ((center_iff ..).mpr ⟨h1,h⟩)⟩
  calc
    _ ≤ ∑ T, Thin.dist M L t T * ∑ y : Fin M,
        if ¬ Good L t β (2*K) y T then (1:ℝ) else 0 :=
      sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hd T) (hw.nn _)
    _ = ∑ y : Fin M, risk M L t (fun T => ¬Good L t β (2*K) y T) := by
      simp only [mul_sum,risk,sum_filter,mul_ite,mul_one,mul_zero]
      rw [sum_comm]
    _ ≤ ∑ _ : Fin M, (risk M L t (fun T => β*M < (oddCount T:ℝ)) + 8*price K) :=
      sum_le_sum fun y _ => fixed_center hm he hl ht hk β y
    _ = _ := by simp [mul_comm,mul_add]

theorem total_bound (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L)
    {b : ℝ} (hb : 0 < b) (h : cyclic M L t / M ≤ β-b) :
    risk M L t (fun T => β*M < (oddCount T:ℝ)) ≤ 16/b^2 / M := by
  have hp : (0:ℝ) < M := by positivity
  have h1 := (div_le_iff₀ hp).mp h
  refine le_trans (risk_mono (fixed_dist hm hl ht) ?_)
    ((tail_total hm hl ht (by positivity : 0 < b*M)).trans ?_)
  · intro T hT
    exact (show b*M < (oddCount T:ℝ)-cyclic M L t by linarith).trans_le (le_abs_self _)
  · let x : ℝ := (b*M)^2/(8*M)
    have hx : 0 < x := by unfold x; positivity
    rw [neg_div,exp_neg,← div_eq_mul_inv]
    calc
      _ ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx
        (by linarith [Real.add_one_le_exp x])
      _ = _ := by unfold x;field_simp;ring

theorem lemma_5_2 {m l u : ℕ → ℕ} (hr : r < β) (hd : 0 < δ)
    (hm : Tendsto m atTop atTop)
    (hc : ∀ᶠ i in atTop, 0 < m i ∧ m i%2=0 ∧ l i ≤ m i ∧ u i ≤ l i)
    (h : Tendsto (fun i => cyclic (m i) (l i) (u i) / m i) atTop (𝓝 r)) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ i in atTop,
      avg (m i) (l i) (u i)
        (fun T => ((T \ centers (l i) (u i) β A T).card:ℝ)) ≤ δ * m i := by
  obtain ⟨K,hk,hp⟩ := choose_K hd
  refine ⟨2*K,by linarith,?_⟩
  let b := (β-r)/2
  have hb : 0 < b := by unfold b; linarith
  have ht := (tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (16/b^2)
  filter_upwards [hc,h.eventually (ge_mem_nhds (show r < β-b by unfold b; linarith)),
    ht.eventually (ge_mem_nhds (half_pos hd))] with i hi hv hu
  obtain ⟨hm',he,hl,hs⟩ := hi
  exact (discard hm' he hl hs hk β).trans (mul_le_mul_of_nonneg_right
    (by linarith [(total_bound hm' hl hs hb hv).trans hu]) (by positivity))

theorem good_reserved {a B p γ : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (h : Reserved a B p β γ r) (hd : 0 < δ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ i : ℕ in atTop, avg (size a (i+1)) (i+1) (kept p (i+1))
      (fun T => ((T \ centers (i+1) (kept p (i+1)) β A T).card:ℝ)) ≤ δ * size a (i+1) := by
  have hs := scheme ha h.1
  exact lemma_5_2 h.2.2.1 hd hs.top
    (Eventually.of_forall fun i => ⟨hs.pos i,size_even _ _,hs.col i,hs.sub i⟩) h.2.2.2.2.1

end Mimics.Quad
