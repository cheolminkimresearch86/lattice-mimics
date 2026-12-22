module

public import Mimics.ResiduePair
public import Mimics.ResidueClose

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


theorem equality_cost (e : ℤ) :
    cost {e-1,e+1} {e,e} = 1/2 := by
  have he : e-1 ≠ e+1 := by omega
  have ht : ({e,e} : Multiset ℤ) = e ::ₘ e ::ₘ 0 := rfl
  rw [cost,sum_pair he,ht]
  simp [res,denom,he,erase_insert_of_ne,poly]
  ring_nf

theorem concentrated (h : E.card = D.card) (he : e ∈ E)
    (ha : ∀ k ∈ E, k = e) (hd : ∀ k ∈ E, k ∉ D)
    (hr : 2 ≤ D.card) (hc : cost D E ≤ 1/2) :
    D = {e-1,e+1} ∧ E = {e,e} := by
  have hm := msum_const (E:=E) (fun i => ((i:ℝ)-e)^2) (v:=0) (by
    intro i hi;rw [ha i hi];norm_num)
  have h1 (j : ℤ) (hj : j ∈ D) := distance_sq (j:=j) (e:=e)
    (fun h => hd e he (h ▸ hj))
  have hs := sum_le_sum h1
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  have h2 : ∑ j ∈ D, ((j:ℝ)-e)^2 ≤ 2 := by linarith [second_cost h e]
  have ht : (D.card:ℝ) ≤ 2 := hs.trans h2
  have hh : D.card = 2 := le_antisymm (by exact_mod_cast ht) hr
  have hu : D ⊆ ({e-1,e+1} : Finset ℤ) := by
    intro i hi
    have hb : ((i:ℝ)-e)^2 ≤ 2 :=
      (single_le_sum (f:=fun j : ℤ => ((j:ℝ)-e)^2) (fun _ _ => sq_nonneg _) hi).trans h2
    have hx : i ≠ e := fun heq => hd _ he (heq ▸ hi)
    have lo : e ≤ i+1 := by
      by_contra! hn
      have hw : (i:ℝ)+2 ≤ e := by exact_mod_cast (by omega : i+2 ≤ e)
      nlinarith
    have up : i ≤ e+1 := by
      by_contra! hn
      have hw : (e:ℝ)+2 ≤ i := by exact_mod_cast (by omega : e+2 ≤ i)
      nlinarith
    simp only [mem_insert,mem_singleton];omega
  refine ⟨eq_of_subset_of_card_le hu (by rw [card_pair (by omega),hh]),?_⟩
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp (h.trans hh)
  rw [ha x (by simp),ha y (by simp)]

theorem least_change (hn : D.Nonempty) (h : E.card = D.card)
    (hd : ∀ k ∈ E, k ∉ D) (hc : cost D E ≤ 1/2) :
    ∃ e : ℤ, D = {e-1,e+1} ∧ E = {e,e} := by
  have hp := card_pos.mpr hn
  have hr : 2 ≤ D.card := by
    by_contra! hh
    linarith [single_pole (by omega) h hd]
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < E.card by omega)
  have ht : E.toFinset.Nonempty := ⟨z,by simpa using hz⟩
  let e := E.toFinset.min' ht
  have he : e ∈ E := Multiset.mem_toFinset.mp (min'_mem _ _)
  have hg (j : ℤ) (hj : j ∈ E) : j=e ∨ j=e+1 := by
    have hl : e ≤ j := min'_le _ _ (Multiset.mem_toFinset.mpr hj)
    have hu : ¬ e+2 ≤ j := fun hu => (separated h he hj hd hu).not_ge hc
    omega
  by_cases hx : e+1 ∈ E
  · exact ((adjacent h hr (hd _ he) (hd _ hx) hg).not_ge hc).elim
  exact ⟨e,concentrated h he (fun i hi => (hg i hi).resolve_right (fun h => hx (h ▸ hi))) hd hr hc⟩

theorem lemma_6_3 : SharpGoal := by
  intro D E hn h hd
  have hu : (∃ e : ℤ, D = {e-1,e+1} ∧ E = {e,e}) → cost D E = 1/2 := by
    rintro ⟨e,rfl,rfl⟩; exact equality_cost e
  exact ⟨le_of_not_gt (fun hx => hx.ne (hu (least_change hn h hd hx.le))),
    fun hh => least_change hn h hd hh.le,hu⟩

end Mimics.Pattern
