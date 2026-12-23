module
public import Mimics.SevenDrift

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1200000
variable {N M L : ℕ} (h : Size N M) (hl : L ≤ M) (n : ℕ) (H p : ℝ)
theorem loc_inj : Function.Injective (fun i : Cand N => (grid h).pos i+3) :=
  fun _ _ he => pos_one _ (Nat.add_right_cancel he)

theorem signal_bounds (hn : Large N n H) (z : Scene M (Cand N)) (j : ℕ) :
    0 ≤ signal h hl n H p z j ∧ signal h hl n H p z j ≤ profile N n H j := by
  let G := grid h
  let B := exposure h hl
  let R := pair G (first N n) (len n)
  let f i := delta (B.p z i) (tiltAt h hl n H p z i)
  change 0 ≤ spread R f j ∧ spread R f j ≤ _
  by_cases he : ∃ i, j ∈ R i
  case neg =>
    push Not at he
    simp [spread,he,(profile_bounds hn j).1]
  obtain ⟨i,hi⟩ := he
  rw [spread_single G hi f]
  have ht := delta_bounds (B.hp z i) (tilt_range h hl n H p hn z i).1
  refine ⟨ht.1,ht.2.trans ?_⟩
  unfold tiltAt
  split
  next =>
    have hd : depth n j + 1 ≤ 4*(depth n (loc h n i)+1) := by
      rw [pair_mem] at hi
      unfold inner at hi
      unfold loc depth;unfold G at hi; omega
    have hs : √((depth n j:ℝ)+1) ≤ 2*√((depth n (loc h n i):ℝ)+1) := by
      have hv := sqrt_le_sqrt (show (depth n j:ℝ)+1 ≤ 4*((depth n (loc h n i):ℝ)+1)
        by exact_mod_cast hd)
      rwa [sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 by simpa only [show (2:ℝ)^2=4 by norm_num] using sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at hv
    have hx : 1/(2*√((depth n (loc h n i):ℝ)+1)) ≤ 2/(2*√((depth n j:ℝ)+1)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    rw [show (2:ℝ)/(2*√((depth n j:ℝ)+1)) = 2*(1/(2*√((depth n j:ℝ)+1))) by ring] at hx
    have hh : 0 ≤ H / √(N:ℝ) := div_nonneg (by linarith [hn.pos]) (sqrt_nonneg _)
    unfold profile;linarith [show 0 ≤ 1/(2*√((depth n j:ℝ)+1)) by positivity]
  next => simpa using (profile_bounds hn j).1

def Rich (z : Scene M (Cand N)) (c : ℝ) :=
  ∀ r l : ℕ, √(N:ℝ)/2 ≤ l → r+l ≤ 4*N+1 →
    c*l ≤ supply (slot h r l) p ((exposure h hl).p z)

theorem lower_signal (hp : 0 < p) (hn : Large N n H) {z : Scene M (Cand N)} {c : ℝ}
    (hz : Rich h hl p z c) (hc : 0 < c)
    {r l : ℕ} (hr : r+l ≤ len n) (hh : √(N:ℝ) ≤ l) (h16 : 16 ≤ l)
    {v : ℝ} (hv : 0 ≤ v) (hf : ∀ j ∈ Ico r (r+l), v ≤ profile N n H j) :
    c*p^2/64 * l * v ≤ ∑ j ∈ Ico r (r+l), signal h hl n H p z j := by
  let a := first N n
  let S := slot h (a+r+4) (l-8)
  have hx : a+r+4+(l-8) ≤ 4*N+1 := by have := hn.upper;unfold len at hr;unfold a first;omega
  have ht : (l:ℝ) ≤ 2*((l-8:ℕ):ℝ) := by exact_mod_cast (by omega : l ≤ 2*(l-8))
  have ht' := hz _ _ (by linarith : √(N:ℝ)/2 ≤ ((l-8:ℕ):ℝ)) hx
  let mark := fun i => (grid h).pos i-a
  have hi (i) (hi : i ∈ S) : inner (grid h) a (len n) i ∧
      loc h n i ∈ Ico r (r+l) ∧ mark i ∈ pair (grid h) a (len n) i := by
    have hj := mem_Ico.mp (mem_filter.mp hi).2
    rw [pair_mem,mem_Ico]; unfold inner loc mark;unfold a at *;omega
  have h1 : Set.InjOn mark S := by
    intro i h1 j h2 he
    have hi' := (hi i h1).1.1;have hj' := (hi j h2).1.1
    apply pos_one (grid h)
    unfold mark at he; unfold a at *; omega
  let P := (exposure h hl).p z
  calc
    _ ≤ supply S p P * (p^2/32*v) := by
      have hl' : c*l/2 ≤ supply S p P := by
        exact le_trans (by nlinarith : c*l/2 ≤ c*((l-8:ℕ):ℝ)) ht'
      linarith only [mul_le_mul_of_nonneg_right hl' (show 0 ≤ p^2/32*v by positivity)]
    _ ≤ ∑ j ∈ S.image mark, signal h hl n H p z j := by
      rw [sum_image h1,supply,sum_mul]
      refine sum_le_sum fun i his => ?_
      by_cases hu : usable p (P i)
      · have hi' := hi i his
        unfold signal drift footprint
        rw [spread_single (grid h) hi'.2.2,ind,ite_eq_left hu,one_mul]
        have hb := delta_lower hp.le hu.1 (by linarith [hu.2] : P i ≤ 1-p)
          (tilt_range h hl n H p hn z i)
        apply le_trans _ hb
        rw [tiltAt,ite_eq_left (And.intro hi'.1 hu)]
        linarith only [mul_le_mul_of_nonneg_left (hf _ hi'.2.1) (sq_nonneg p)]
      · rw [ind,ite_eq_right hu,zero_mul];exact (signal_bounds h hl n H p hn z _).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i h' => by
      have hj := mem_Ico.mp (mem_filter.mp h').2
      rw [mem_Ico];unfold mark;omega)
      (fun j _ _ => (signal_bounds h hl n H p hn z j).1)

variable {N M L n : ℕ} {H p c : ℝ}
/-- The leftmost index of the length-l interval starting at inward distance r. -/
theorem gain_of_rich {h : Size N M} {hl : L ≤ M} (hp : 0 < p) (hn : Large N n H)
    (hs : 16 ≤ √(N:ℝ)) {z : Scene M (Cand N)} (hz : Rich h hl p z c) (hc : 0 < c) :
    Gain N n H (c*p^2/256) (signal h hl n H p z) := by
  have hh : 0 < H := by linarith [hn.pos]
  have hN : 0 < √(N:ℝ) := by linarith
  have hl' : √(N:ℝ) ≤ (n:ℝ) := by
    have ht : (N:ℝ) ≤ n := by exact_mod_cast hn.lower
    nlinarith [sq_sqrt (Nat.cast_nonneg N)]
  have hi (j : ℕ) (hj : √(N:ℝ) ≤ j) : 16 ≤ j :=
    by exact_mod_cast (hs.trans hj)
  refine ⟨signal_bounds h hl n H p hn z,?_,?_⟩
  · apply le_trans _ (lower_signal h hl n H p hp hn hz hc (r:=n-n/2) (by unfold len;omega)
      hl' (hi n hl') (show 0 ≤ H/√(N:ℝ) by positivity)
      (fun j _ => le_add_of_nonneg_right (by positivity)))
    rw [← mul_div_assoc,le_div_iff₀ hN]
    have hm : √(N:ℝ)^2 ≤ 4*(n:ℝ) := by
      rw [sq_sqrt (Nat.cast_nonneg N)]
      have : (N:ℝ) ≤ n := by exact_mod_cast hn.lower
      linarith [Nat.cast_nonneg (α:=ℝ) N]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0≤c*p^2*H by positivity)]
  · intro r hr hq side
    have hv := hi r hr
    have ht : idx n side r r + r ≤ len n := by
      have := hn.lower;unfold idx len;split <;> omega
    apply le_trans _ (lower_signal h hl n H p hp hn hz hc ht hr hv
      (show 0 ≤ 1/(4*√(r:ℝ)) by positivity) (fun j => ring_profile hn (r:=r) (by omega) side (j:=j)))
    have hu := hN.trans_le hr
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [congrArg (fun t => c*p^2*t) (sq_sqrt (Nat.cast_nonneg r))]


end Mimics.Seven
