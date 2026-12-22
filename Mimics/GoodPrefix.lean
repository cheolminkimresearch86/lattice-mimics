module

public import Mimics.GoodSeries

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Cover Parity Frequency Thin
variable {M L t n : ℕ}


variable {K β : ℝ}

def pointError (t : ℕ) (a n : ℕ) (T : Finset (Fin M)) :=
  |(tally (bit T) a n:ℝ) - (n:ℝ)*t/M|
def rootError (L t : ℕ) (a n : ℕ) (T : Finset (Fin M)) :=
  |(tally (mark T) a n:ℝ) - (n:ℝ)*cyclic M L t/M|

def leftStart (y : Fin M) (n : ℕ) := y.val+M+1-n

def allFour (L t : ℕ) (A : ℝ) (y : Fin M) (T : Finset (Fin M)) (n : ℕ) :=
  pointError t y.val n T ≤ radius A n ∧
  pointError t (leftStart y n) n T ≤ radius A n ∧
  rootError L t (y.val+1) n T ≤ radius A n ∧
  rootError L t (leftStart y n) n T ≤ radius A n

def Good (L t : ℕ) (β A : ℝ) (y : Fin M) (T : Finset (Fin M)) :=
  (oddCount T:ℝ) ≤ β*M ∧ ∀ n, n ≤ M → allFour L t A y T n

theorem zero_prefix {A : ℝ} (ha : 0 ≤ A) (L t : ℕ) (y : Fin M) (T : Finset (Fin M)) :
    allFour L t A y T 0 := by
  simp [allFour,pointError,rootError,tally,radius,ha]

theorem bill_point (hm : 0 < M) (hl : L ≤ M) (ht : t ≤ L) (hk : 1 ≤ K)
    (a : ℕ) {i : ℕ} (hi : i < M) :
    risk M L t (fun T => radius (2*K) (i+1) < pointError t a (i+1) T) ≤ bill K i := by
  have hp : 0 < K := by linarith
  refine le_trans ?_ ((tail_bit hm hl ht a (Nat.succ_le_of_lt hi) (Nat.succ_pos _)
    (by unfold gauge;positivity : 0 < gauge K (i+1))).trans (exp_price hp i))
  apply risk_mono (fixed_dist hm hl ht)
  exact fun _ h => lt_trans (lt_of_lt_of_le (lt_add_one _) (margin hk _)) h

theorem bill_root (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L) (hk : 1 ≤ K)
    (a : ℕ) {i : ℕ} (hi : i < M) :
    risk M L t (fun T => radius (2*K) (i+1) < rootError L t a (i+1) T) ≤ bill K i := by
  have hp : 0 < K := by linarith
  refine le_trans ?_ ((tail_mark hm he hl ht a (Nat.succ_le_of_lt hi) (Nat.succ_pos _)
    (by unfold gauge; positivity : 0 < gauge K (i+1))).trans (exp_price hp i))
  exact risk_mono (fixed_dist hm hl ht) (fun _ h => (margin hk _).trans_lt h)

theorem bill_four (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L) (hk : 1 ≤ K)
    (y : Fin M) {i : ℕ} (hi : i < M) :
    risk M L t (fun T => ¬allFour L t (2*K) y T (i+1)) ≤ 4 * bill K i := by
  have hw := fixed_dist hm hl ht
  let l := leftStart y (i+1)
  let P := fun a (T : Finset (Fin M)) => radius (2*K) (i+1) < pointError t a (i+1) T
  let Q := fun a (T : Finset (Fin M)) => radius (2*K) (i+1) < rootError L t a (i+1) T
  have hp := (risk_or hw (P y.val) (P l)).trans
    (add_le_add (bill_point hm hl ht hk y.val hi) (bill_point hm hl ht hk l hi))
  have hq := (risk_or hw (Q (y.val+1)) (Q l)).trans
    (add_le_add (bill_root hm he hl ht hk (y.val+1) hi) (bill_root hm he hl ht hk l hi))
  have h := (risk_or hw _ _).trans (add_le_add hp hq)
  rw [show 4*bill K i = bill K i+bill K i+(bill K i+bill K i) by ring]
  refine le_trans (risk_mono hw ?_) h
  intro T hT
  simp only [P,Q,l,← not_le]
  unfold allFour at hT
  tauto

theorem fixed_center (hm : 0 < M) (he : M%2=0) (hl : L ≤ M) (ht : t ≤ L) (hk : 1 ≤ K)
    (β : ℝ) (y : Fin M) :
    risk M L t (fun T => ¬ Good L t β (2*K) y T) ≤
    risk M L t (fun T => β*M < (oddCount T:ℝ)) + 8*price K := by
  have hw := fixed_dist hm hl ht
  let P := fun i (T : Finset (Fin M)) => ¬allFour L t (2*K) y T (i+1)
  refine le_trans (risk_mono hw ?_) ((risk_or hw (fun T => β*M < (oddCount T:ℝ))
    (fun T => ∃ i ∈ range M, P i T)).trans (add_le_add le_rfl ?_))
  · intro T h
    by_cases ht' : β*M < (oddCount T:ℝ)
    · exact Or.inl ht'
    right
    by_contra hn
    apply h
    refine ⟨le_of_not_gt ht',fun n hn' => ?_⟩
    cases n with
    | zero => exact zero_prefix (by linarith) _ _ _ _
    | succ i => exact of_not_not fun hi => hn ⟨i,mem_range.mpr hn',hi⟩
  · refine (risk_union hw (range M) P).trans ?_
    calc
      _ ≤ ∑ i ∈ range M, 4 * bill K i :=
        sum_le_sum fun i hi => bill_four hm he hl ht hk y (mem_range.mp hi)
      _ = 4 * ∑ i ∈ range M, bill K i := (mul_sum ..).symm
      _ ≤ _ := by linarith [bill_sum (by linarith : 0 < K) M]

end Mimics.Quad
