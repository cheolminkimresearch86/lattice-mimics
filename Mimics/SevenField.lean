module

public import Mimics.SevenSwap
public import Mimics.CycleEnergy

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
open scoped Classical
variable {ι : Type} {M L : ℕ} (G : Blocks ι M)
def slope (i : ι) (k : Fin M) := kernel (left G i) k - kernel (right G i) k +
  kernel (atB G i 5) k - kernel (atB G i 4) k
def mixed (i j : ι) := slope G i (left G j) - slope G i (right G j) +
  slope G i (atB G j 5) - slope G i (atB G j 4)
def force (T : Finset (Fin M)) (i : ι) :=
  2 * (∑ k ∈ T, slope G i k) + mixed G i i
def coupling (e : Edges ι) := if e.1 = e.2 then 0 else mixed G e.1 e.2
def bondRate (e : Edges ι) := exp (coupling G e) - 1
def fugacity (T : Finset (Fin M)) (i : ι) :=
  if Eligible G T i then exp (force G T i) else 0
def anchor (L : ℕ) (T : Finset (Fin M)) :=
  if Canon G T then prob M L T else 0
theorem fugacity_nn (T : Finset (Fin M)) (i : ι) : 0 ≤ fugacity G T i := by
  unfold fugacity;split; exact (exp_pos _).le;exact le_rfl

variable [Fintype ι] [DecidableEq ι] (T : Finset (Fin M)) (x : ι → Bool)
theorem action_turn (hc : Canon G T) (hx : Live G T x) :
    action (turn G T x) = action T + (∑ i, bit (x i) * force G T i) +
      ∑ e, bit (active x e) * coupling G e := by
  have h0 : (∑ k ∈ T, ∑ j ∈ turn G T x, kernel k j) =
      action T + ∑ i, bit (x i) * ∑ k ∈ T, slope G i k := by
    simp_rw [turn_sum G T x hc hx,action,sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [slope,symmK k,symmK k (right G i),
      symmK k (atB G i 5),symmK k (atB G i 4)]
  have h1 (i : ι) :
      (∑ j ∈ turn G T x, kernel (left G i) j) - (∑ j ∈ turn G T x, kernel (right G i) j) +
      (∑ j ∈ turn G T x, kernel (atB G i 5) j) - (∑ j ∈ turn G T x, kernel (atB G i 4) j) =
      (∑ k ∈ T, slope G i k) + ∑ j, bit (x j)*mixed G i j := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact turn_sum G T x hc hx (slope G i)
  have h2 (i : ι) :
      bit (x i)* (∑ j, bit (x j)*mixed G i j) =
      bit (x i)*(mixed G i i) +
      ∑ j, bit (active x (i,j))*coupling G (i,j) := by
    rw [mul_sum,← sum_ite_eq_of_mem (s:=univ) i (fun k =>
      bit (x k)*(mixed G k k)) (mem_univ _),← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      cases x i <;> simp [bit,coupling]
    · cases hi : x i <;> cases hj : x j <;> simp [coupling,active,h,hi,hj,bit]
  unfold action
  rw [turn_sum G T x hc hx,h0,Fintype.sum_prod_type]
  simp only [h1,mul_add,h2,sum_add_distrib]
  unfold action force
  simp only [mul_add,mul_left_comm (bit _) (2:ℝ),← mul_sum,sum_add_distrib]
  ring

omit [DecidableEq ι] in
theorem gibbs_exp (hx : Live G T x) :
    gibbs (fugacity G T) (bondRate G) x =
      exp ((∑ i, bit (x i) * force G T i) + ∑ e, bit (active x e) * coupling G e) := by
  rw [gibbs,exp_add,exp_sum,exp_sum]
  congr 1
  · exact prod_congr rfl fun i _ => by
      cases h : x i
      · simp [fac,bit]
      · simp [fac,bit,fugacity,hx i h]
  · refine prod_congr rfl fun e _ => ?_
    cases active x e <;> simp [fac,bit,bondRate]

theorem factor_prob (hm : 0 < M) (hl : L ≤ M) (hc : Canon G T) (hx : Live G T x) :
    prob M L T * gibbs (fugacity G T) (bondRate G) x = prob M L (turn G T x) := by
  have he : (turn G T x).card = T.card := by
    have hn := turn_sum G T x hc hx (fun _ => 1)
    simpa using hn
  by_cases ht : T.card = L
  · rw [prob_action hm hl T ht,prob_action hm hl _ (he.trans ht),gibbs_exp G T x hx,
      action_turn G T x hc hx,add_assoc,exp_add (action T),div_mul_eq_mul_div]
  · have hz (U) (h : Finset.card U ≠ L) : prob M L U = 0 :=
      by by_contra hn; exact h ((Quad.grid_fixed hm hl).rank U hn)
    rw [hz _ ht,hz _ (by omega),zero_mul]

end Mimics.Seven
