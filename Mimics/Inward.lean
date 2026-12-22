module

public import Mimics.DriftProbability

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {D n r l N : ℕ} {f : ℕ → ℝ}
def rotate (D : ℕ) (b : Bool) (j : ℕ) := if b then D-1-j else j
def face (D : ℕ) (b : Bool) (w : ℕ → ℝ) (j : ℕ) :=
  if j < D then w (rotate D b j) else 0

theorem reflect_sum (D : ℕ) (b : Bool) (f : ℕ → ℝ) :
    ∑ j ∈ range D, f (rotate D b j) = ∑ j ∈ range D, f j := by
  cases b
  · rfl
  · exact sum_range_reflect _ _

theorem face_nonneg (b : Bool) (hn : ∀ j, 0 ≤ f j) : W D (face D b f) := by
  constructor
  · intro j; unfold face;split;exact hn _;exact le_rfl
  · intro j hj;simp [face,not_lt.mpr hj]
theorem face_dot (b : Bool) (w e : ℕ → ℝ) :
    dot D (face D b w) e = dot D w (face D b e) := by
  unfold dot
  rw [← reflect_sum D b (fun j => w j * face D b e j)]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have h1 : rotate D b j < D := by unfold rotate;split <;> omega
  have h2 : rotate D b (rotate D b j) = j := by unfold rotate;split <;> omega
  simp only [face,h,h1,↓reduceIte,h2]

theorem face_sq (D : ℕ) (b : Bool) (w : ℕ → ℝ) :
    energy D (face D b w) = energy D w := by
  unfold energy
  rw [← reflect_sum D b (fun j => w j ^ 2)]
  exact sum_congr rfl fun j hj => by rw [face,ite_eq_left (mem_range.mp hj)]

theorem face_total (h : D ≤ 5*N) (b : Bool) (hw : ∀ j, f j ≤ 1) :
    total D (face D b f) ≤ 5*N := by
  calc
    _ ≤ ∑ _ ∈ range D, (1:ℝ) := sum_le_sum fun j hj => by
      rw [face,ite_eq_left (mem_range.mp hj)]; exact hw _
    _ ≤ _ := by simp;exact_mod_cast h

theorem face_V (b : Bool) (hn : ∀ j, 0 ≤ f j) (hu : ∀ j, f j ≤ 1)
    (hz : ∀ j, j<r → f j=0) (hd : ∀ j, r ≤ j → f (j+1) ≤ f j) :
    V D (face D b f) ≤ 1 := by
  cases b
  · let w := face D false f
    by_cases h : r < D
    · let g := fun j => w (max j r)
      have he (j : ℕ) (hj : j ∈ range D) : max (w j-w (j+1)) 0 = g j - g (j+1) := by
        have ht := mem_range.mp hj
        by_cases ha : r ≤ j
        · rw [max_eq_left (sub_nonneg.mpr (show w (j+1) ≤ w j by
            unfold w face;rw [ite_eq_left ht];split;exact hd j ha;exact hn _))]
          simp [g,ha,ha.trans (Nat.le_succ _)]
        · have hh := (face_nonneg (D:=D) false hn).1 (j+1)
          have hw : w j = 0 := by simp [w,face,rotate,ht,hz j (by omega)]
          rw [hw,max_eq_right (sub_nonpos.mpr hh)]
          simp [g,show j≤r by omega,show j+1≤r by omega]
      change ∑ j ∈ range D, max (w j-w (j+1)) 0 ≤ _
      rw [sum_congr rfl he,sum_range_sub']
      simpa [g,w,h.le,h,face,rotate,show 0<D by omega] using hu r
    · have hw : w = fun _ => 0 := by
        funext j;unfold w face;split;exact hz _ (by simp [rotate];omega);rfl
      change V D w ≤ _
      simp [V,hw]
  · let w := face D true f
    by_cases h : r < D
    · let k := D-1-r
      have hb : k < D := by unfold k;omega
      have he (j : ℕ) (hj : j ∈ range D) :
          max (w j-w (j+1)) 0 ≤ if j=k then (1:ℝ) else 0 := by
        have ht := mem_range.mp hj
        split
        next =>
          exact max_le ((sub_le_self _ ((face_nonneg true hn).1 _)).trans (by
            unfold w face;rw [ite_eq_left ht];exact hu _)) zero_le_one
        next hne =>
          rw [max_le_iff];refine ⟨sub_nonpos.mpr ?_,le_rfl⟩
          unfold w face;rw [ite_eq_left ht];simp only [rotate,↓reduceIte]
          rcases lt_or_gt_of_ne hne with h1|h1
          · rw [ite_eq_left (by omega : j+1 < D),show D-1-j=D-1-(j+1)+1 by omega]
            exact hd _ (by omega)
          · rw [hz _ (by omega : D-1-j<r)];split;exact hn _;exact le_rfl
      exact (sum_le_sum he).trans (by simp [hb])
    · have hw : w = fun _ => 0 := by
        funext j;unfold w face;split;exact hz _ (by simp [rotate];omega);rfl
      change V D w ≤ _
      simp [V,hw]

end Mimics.Cuts
