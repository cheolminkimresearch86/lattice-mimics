module

public import Mimics.StartScore

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Cover Parity Scalar Frequency
variable {M D L a l r : ℕ} {w : ℕ → ℝ}

def charges (hm : 0 < M) (a D : ℕ) (w : ℕ → ℝ) :=
  extendCost (Quad.seg hm a D) (fun i => 2*w i.val)

theorem charges_box (hm : 0 < M) (a : ℕ) (hD : D ≤ M) (_lr : l < r) (hr : r ≤ D) :
    Osc (charges hm a D (box l r)) (fun T => Quad.edges T (a+l) (r-l)) := by
  have he := Quad.seg_inj hm a hD
  simp_rw [Quad.edges,Quad.arc_line hm]
  have hi := Quad.seg_inj hm (a+l) (show r-l ≤ M by omega)
  have ho := restrict_osc hi (Quad.score_lip line sublist_line (r-l))
  intro S k hk
  refine (ho S k hk).trans ?_
  by_cases h : k ∈ Set.range (Quad.seg hm (a+l) (r-l))
  · obtain ⟨i,rfl⟩ := h
    let j : Fin D := ⟨l+i.val,by omega⟩
    have hj : Quad.seg hm (a+l) (r-l) i = Quad.seg hm a D j := by
      unfold Quad.seg; congr 1; simp [j]; ring
    rw [cost_at hi,hj,charges,cost_at he]
    simp [box,j,show l+i.val < r by omega]
  · rw [cost_off _ _ _ h]
    unfold charges extendCost box
    apply sum_nonneg; intro i _; split <;> simp; split <;> norm_num

theorem box_mass (_hl : l < r) (hr : r ≤ D) :
    ∑ j ∈ range D, box l r j = ((r-l:ℕ):ℝ) := by
  simpa [dot] using (dot_box (l:=l) (fun _ => 1) hr)

def total (D : ℕ) (w : ℕ → ℝ) := ∑ j ∈ range D, w j
def energy (D : ℕ) (w : ℕ → ℝ) := ∑ j ∈ range D, w j^2

theorem charges_sq (hm : 0 < M) (a : ℕ) (hD : D ≤ M) (w : ℕ → ℝ) :
    ∑ k, charges hm a D w k ^ 2 = 4*energy D w := by
  rw [charges,cost_sum (Quad.seg_inj hm a hD),energy,← Fin.sum_univ_eq_sum_range _ D,mul_sum]
  exact sum_congr rfl fun i _ => by ring

def GoodLayer (hm : 0 < M) (L a D : ℕ) (w : ℕ → ℝ) (v : ℝ) :=
  ∃ F, Osc (charges hm a D w) F ∧
    (∀ T, dot D w (A a D T) - F T ∈ Set.Icc (0:ℝ) v) ∧
    total D w * rate M L - E (prob M L) F ∈ Set.Icc (0:ℝ) v

theorem layer_sum (hm : 0 < M) (L a D : ℕ) {v u d : ℝ} {f g : ℕ → ℝ}
    (hf : GoodLayer hm L a D f v) (hg : GoodLayer hm L a D g u) (hd : 0 < d) :
    GoodLayer hm L a D (fun j => f j + d*g j) (v+d*u) := by
  obtain ⟨F,hF,hs,ht⟩ := hf
  obtain ⟨G,hG,hx,hy⟩ := hg
  have add {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) v) (hy : y ∈ Set.Icc (0:ℝ) u) :
      x+d*y ∈ Set.Icc (0:ℝ) (v+d*u) :=
    ⟨add_nonneg hx.1 (mul_nonneg hd.le hy.1),add_le_add hx.2 (mul_le_mul_of_nonneg_left hy.2 hd.le)⟩
  refine ⟨fun T => F T+d*G T,?_,?_,?_⟩
  · intro S k hk
    have hc : charges hm a D (fun j => f j + d*g j) k =
        charges hm a D f k + d*charges hm a D g k := by
      unfold charges extendCost
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split <;> ring
    rw [hc,show F (insert k S)+d*G (insert k S)-(F S+d*G S) =
        F (insert k S)-F S+d*(G (insert k S)-G S) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hd]
    exact add_le_add (hF _ _ hk) (mul_le_mul_of_nonneg_left (hG _ _ hk) hd.le)
  · intro T
    convert add (hs T) (hx T) using 1
    simp only [dot,add_mul,mul_assoc,sum_add_distrib,← mul_sum]; ring
  · convert add ht hy using 1
    simp only [E,total,mul_add,sum_add_distrib,← mul_sum,
      mul_left_comm (prob M L _) d]
    ring

theorem layer_score (hm : 0 < M) (he : M%2 = 0) (hl : L ≤ M) (a : ℕ) (hD : D ≤ M)
    (hw : W D w) : GoodLayer hm L a D w (V D w) := by
  refine layers D (GoodLayer hm L a D) ?_ ?_ w hw
  · exact ⟨fun _ => 0,by simp [Osc,charges,extendCost],by simp [dot],by simp [total,E]⟩
  · intro f v hf l r h hr d hd
    have hg : GoodLayer hm L a D (box l r) 1 := by
      refine ⟨_,charges_box hm a hD h hr,fun T => A_interval T a h hr,?_⟩
      rw [total,box_mass h hr]
      exact mean_interval hm he hl _ _
    simpa only [mul_one] using layer_sum hm L a D hf hg hd

end Mimics.Cuts
