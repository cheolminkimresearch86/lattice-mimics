module

public import Mimics.ResidueMoments

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {D : Finset ℤ} {E : Multiset ℤ} {x : ℝ} {i j d e f : ℤ}


theorem second_cost (h : E.card = D.card) (o : ℝ) :
    (∑ i ∈ D, ((i:ℝ)-o)^2) - 2*msum E (fun i => ((i:ℝ)-o)^2) ≤ 4*cost D E := by
  have hy : 4*(∑ i ∈ D, res D E i * ((i:ℝ)-o)) ≤
      4*cost D E + ∑ i ∈ D, ((i:ℝ)-o)^2 := by
    rw [cost,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (2*res D E i-((i:ℝ)-o))]
  linarith [res_lower h o]

theorem msum_const (g : ℤ → ℝ) {v : ℝ} (h : ∀ i ∈ E, g i = v) :
    msum E g = E.card * v := by
  unfold msum
  rw [Multiset.map_congr rfl (g:=fun _ : ℤ => v) h]
  simp

theorem single_pole (hd : D.card = 1) (h : E.card = D.card)
    (hdis : ∀ e ∈ E, e ∉ D) : (1:ℝ) ≤ cost D E := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp hd
  obtain ⟨e,rfl⟩ := Multiset.card_eq_one.mp (h.trans (card_singleton _))
  have hne : e ≠ j := by simpa using hdis e (by simp)
  simp [cost,res,denom,poly]
  rcases lt_or_gt_of_ne hne with hx|hx
  · have hlt : (e:ℝ)+1 ≤ j := by exact_mod_cast (by omega : e+1 ≤ j)
    linarith [le_abs_self ((j:ℝ)-e)]
  · have hlt : (j:ℝ)+1 ≤ e := by exact_mod_cast (by omega : j+1 ≤ e)
    linarith [neg_le_abs ((j:ℝ)-e)]

theorem distance_sq (hne : j ≠ e) : 1 ≤ ((j:ℝ)-e)^2 := by
  rcases lt_or_gt_of_ne hne with hx|hx
  · have hlt : (j:ℝ)+1 ≤ e := by exact_mod_cast (by omega : j+1 ≤ e)
    nlinarith
  · have hlt : (e:ℝ)+1 ≤ j := by exact_mod_cast (by omega : e+1 ≤ j)
    nlinarith

theorem adjacent (h : E.card = D.card) (hr : 2 ≤ D.card)
    (hl : e ∉ D) (hu : e+1 ∉ D) (hE : ∀ i ∈ E, i=e ∨ i=e+1) :
    1/2 < cost D E := by
  let o : ℝ := e + (1:ℝ)/2
  have hm := msum_const (E:=E) (fun i => ((i:ℝ)-o)^2) (v:=1/4) (by
    intro i hi
    rcases hE i hi with rfl|rfl <;> unfold o <;> push_cast <;> ring)
  have hs : (D.card:ℝ)*(9/4) ≤ ∑ i ∈ D, ((i:ℝ)-o)^2 := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun i hi => ?_
    have h1 : e ≠ i := by rintro rfl; contradiction
    have h2 : e+1 ≠ i := fun hh => hu (hh.symm ▸ hi)
    unfold o
    rcases le_or_gt i e with h'|h'
    · have hlt : (i:ℝ)+1 ≤ e := by exact_mod_cast (by omega : i+1 ≤ e)
      nlinarith
    · have hlt : (e:ℝ)+2 ≤ i := by exact_mod_cast (by omega : e+2 ≤ i)
      nlinarith
  rw [h] at hm
  have hc : (2:ℝ) ≤ D.card := by exact_mod_cast hr
  linarith [second_cost h o]

end Mimics.Pattern
