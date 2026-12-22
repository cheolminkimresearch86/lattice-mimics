module

public import Mimics.PositiveMask
public import Mimics.TraceShifts
public import Mimics.CylinderEquality

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}


def win (n : ℕ) := box 0 n

theorem mem_win {i : ℤ} : i ∈ win n ↔ -(n:ℤ) ≤ i ∧ i ≤ n := by simp [win,box]

theorem win_mono : Monotone win := by
  intro n m h i hi
  rw [mem_win] at *
  omega

theorem card_win (n : ℕ) : (win n).card = 2*n+1 := by
  simp only [win,box,Int.card_Icc];omega

theorem win_top : Tendsto win atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  obtain ⟨m,h⟩ := box_exists 0 s
  exact (eventually_ge_atTop m).mono fun n hn => h.trans (win_mono hn)

def Mask.profile (K : Mask a B) (n : ℕ) (j : ℤ) := ∑ i ∈ win n, K.p (j-i)

theorem Mask.trace (K : Mask a B) (θ : ℝ) (n : ℕ) : BandSeq a θ B (K.profile n) :=
  BandSeq.sum (G:=fun i j => K.p (j-i)) _ (K.band.translate θ)

theorem Mask.row (K : Mask a B) (j : ℤ) : HasSum (fun i => K.p (j-i)) 1 :=
  (Equiv.subLeft j).hasSum_iff.mpr K.norm

theorem Mask.valid (K : Mask a B) (ha : 0 < a) : Expanding K.profile := by
  constructor
  · intro n
    refine ⟨fun j => ?_,fun j => ?_,(K.trace 0 n).summable ha⟩
    · exact sum_pos (fun i _ => K.pos _) ⟨0,mem_win.mpr (by omega)⟩
    · exact ((K.row j).summable.sum_le_tsum (win n) fun i _ => (K.pos _).le).trans_eq (K.row j).tsum_eq
  · intro j n m h
    exact sum_le_sum_of_subset_of_nonneg (win_mono h) fun i _ _ => (K.pos _).le
  · intro j
    exact (show Tendsto (fun s : Finset ℤ => ∑ i ∈ s, K.p (j-i)) atTop (𝓝 1) from
      K.row j).comp win_top

def Mask.moment (K : Mask a B) (i : ℤ) := |(i:ℝ)|^6 * K.p i
def Mask.price (K : Mask a B) := ∑' i, K.moment i

theorem Mask.moment_nn (K : Mask a B) (i : ℤ) : 0 ≤ K.moment i :=
  mul_nonneg (by positivity) (K.pos i).le

theorem Mask.price_nn (K : Mask a B) : 0 ≤ K.price := tsum_nonneg K.moment_nn

theorem Mask.far (K : Mask a B) {i j : ℤ} (h : i ∈ win n) (hj : j ∉ win (n+k)) :
    (k:ℝ)^6 * K.p (i-j) ≤ K.moment (i-j) ∧ (k:ℝ)^6 * K.p (j-i) ≤ K.moment (j-i) := by
  rw [mem_win] at h hj
  have hh : (k:ℝ) ≤ |((i-j:ℤ):ℝ)| := by exact_mod_cast (by have := le_abs_self (i-j);have := neg_le_abs (i-j);omega : (k:ℤ) ≤ |i-j|)
  have hh' : (k:ℝ) ≤ |((j-i:ℤ):ℝ)| := by rwa [Int.cast_sub,abs_sub_comm,←Int.cast_sub]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (K.pos _).le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh' _) (K.pos _).le⟩

end Mimics.Pattern
