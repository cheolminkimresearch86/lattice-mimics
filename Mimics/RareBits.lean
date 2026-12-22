module

public import Mimics.BondBudget

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind;split <;> norm_num
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind;split <;> norm_num

theorem exp_count {q : ι → Bool → ℝ} (hp : Prob p)
    (hq : ∀ i b, q i b = 0 ∨ q i b = 1) (t : ℝ) :
    Pr (trials p) (fun x => t ≤ ∑ i, q i (x i)) ≤
      exp (3*(∑ i, E (coin (p i)) (q i)) - t) := by
  have hb (i : ι) : E (coin (p i)) (fun b => exp (q i b)) ≤ exp (3*E (coin (p i)) (q i)) := by
    have hu : exp 1 ≤ 4 := by
      rw [show (1:ℝ)=1/2+1/2 by norm_num,exp_add]
      nlinarith [exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num : (1:ℝ)/2 < 1), exp_pos (1/2)]
    have h0 := coin_law (hp i)
    have h1 := monoE (f:=fun b => exp (q i b)) (g:=fun b => 1+3*q i b) h0
      (fun b => by rcases hq i b with e|e <;> rw [e] <;> simp; linarith)
    rw [E] at h1
    apply h1.trans
    rw [E];simp only [mul_add,mul_one,sum_add_distrib,h0.norm,mul_left_comm (coin _ _) 3,← mul_sum]
    rw [add_comm];exact add_one_le_exp _
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ E (trials p) (fun x => ∏ i, exp (q i (x i))) := by
      rw [Pr,E,E,sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_assoc,← exp_sum]
      apply mul_le_mul_of_nonneg_left _ ((trials_law hp).nn _)
      split
      next h => rw [one_mul];exact exp_le_exp.mpr h
      next => rw [zero_mul];exact (exp_pos _).le
    _ ≤ _ := by
      rw [trials,tensor_E _ (fun i b => exp (q i b)),mul_sum,exp_sum]
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun b _ =>
        mul_nonneg ((coin_law (hp i)).nn b) (exp_pos _).le) fun i _ => hb i

variable {M : ℕ} (G : Blocks ι M)
theorem fees (h : Sparse G) (S : Finset ι) (x : ι → Bool) :
    Pr (trials (bonds (bondRate G) x)) (fun y => (S.card:ℝ)/4 ≤ fee S y) ≤
      exp (-(S.card:ℝ)/8) := by
  let q := fun (e : Edges ι) (b : Bool) => if meets S e then bit b else 0
  have hq : ∀ e b, q e b = 0 ∨ q e b = 1 := by
    intro e b; unfold q bit; split_ifs <;> simp
  have he (e : Edges ι) :
      E (coin (bonds (bondRate G) x e)) (q e) =
        if meets S e then bonds (bondRate G) x e else 0 := by
    by_cases hh : meets S e <;> simp [q,E,coin,bit,hh]
  refine (exp_count (bonds_prob (interaction G) x) hq _).trans (exp_le_exp.mpr ?_)
  simp_rw [he]
  linarith [bond_mean G h S x,Nat.cast_nonneg (α:=ℝ) S.card]

def Rare (p d : ℝ) (b : Bool) := coin p b < d
def surprises (S : Finset ι) (p : ι → ℝ) (d : ℝ) (x : ι → Bool) :=
  ∑ i ∈ S, ind (Rare (p i) d (x i))
theorem rare_count (hp : Prob p) (S : Finset ι) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Pr (trials p) (fun x => t ≤ surprises S p d x) ≤ exp (6*S.card*d-t) := by
  let q := fun i b => if i ∈ S then ind (Rare (p i) d b) else 0
  have hq : ∀ i b, q i b = 0 ∨ q i b = 1 := by
    intro i b;unfold q ind;split_ifs <;> simp
  have he : ∑ i, E (coin (p i)) (q i) ≤ S.card * (2*d) := by
    have hv (i) (b : Bool) : coin (p i) b * ind (Rare (p i) d b) ≤ d := by
      unfold ind Rare; split <;> linarith
    have ht := sum_le_sum (s:=univ) (f:=fun i => E (coin (p i)) (q i))
      (g:=fun i => if i ∈ S then 2*d else 0) fun i _ => by
        by_cases hi : i ∈ S
        · simp only [q,hi,↓reduceIte,E,Fintype.sum_bool];linarith [hv i true,hv i false]
        · simp [hi,q,E]
    simpa [← sum_filter] using ht
  have ht := exp_count hp hq t
  have eq (x : ι → Bool) : surprises S p d x = ∑ i, q i (x i) := by
    simp [surprises,q]
  simp_rw [eq]
  exact ht.trans (exp_le_exp.mpr (by linarith))

end Mimics.Cuts
