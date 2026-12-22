module

public import Mimics.DyadicData
public import Mimics.RingIntegral

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}


theorem pow_cover (x : ℝ) : ∃ i : ℕ, x ≤ (2:ℝ)^i := by
  refine ⟨⌈x⌉₊,(Nat.le_ceil x).trans ?_⟩
  exact_mod_cast (Nat.lt_two_pow_self (n:=⌈x⌉₊)).le

noncomputable def firstPower (x : ℝ) : ℕ := Nat.find (pow_cover x)
def startPower (N : ℕ) (d : ℝ) : ℕ := 2 ^ firstPower (4*max d √(N:ℝ))

theorem power_upper {x : ℝ} (hx : 1 ≤ x) : (2:ℝ)^firstPower x ≤ 2*x := by
  generalize hi : firstPower x = i
  cases i with
  | zero => rw [pow_zero];linarith
  | succ i =>
    have ht : i < Nat.find (pow_cover x) := by change i < firstPower x;rw [hi];omega
    have hm := not_le.mp (Nat.find_min (pow_cover x) ht)
    rw [pow_succ];linarith

def powerIndex (N : ℕ) (d : ℝ) (i : ℕ) := startPower N d * 2^i


theorem dyadic_index (N i : ℕ) (d : ℝ) : DyadicRadius (powerIndex N d i) := by
  exact ⟨firstPower (4*max d √(N:ℝ)) + i,(pow_add _ _ _).symm⟩

theorem power_start (_hd : 1 ≤ d) (N i : ℕ) :
    4*d ≤ (powerIndex N d i:ℝ) ∧ 4*√(N:ℝ) ≤ (powerIndex N d i:ℝ) := by
  have h1 : 4*max d √(N:ℝ) ≤ (startPower N d:ℝ) := by
    unfold startPower
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact Nat.find_spec (pow_cover _)
  have h2 : (startPower N d:ℝ) ≤ powerIndex N d i := by
    unfold powerIndex
    rw [Nat.cast_mul]
    apply le_mul_of_one_le_right (by positivity)
    exact_mod_cast (by positivity : 0 < (2:ℕ)^i)
  constructor <;> linarith [le_max_left d √(N:ℝ),le_max_right d √(N:ℝ)]

theorem double_power (N : ℕ) (d : ℝ) (i : ℕ) :
    powerIndex N d (i+1) = 2*powerIndex N d i := by unfold powerIndex;rw [pow_succ];ring

theorem limit_power (hd : 1 ≤ d) (N : ℕ) :
    ∃ m : ℕ, (∀ i < m, InRing N d (powerIndex N d i)) ∧ N < 8*powerIndex N d m := by
  have hp : 1 ≤ startPower N d := by
    have hh := (power_start hd N 0).1
    simp only [powerIndex,pow_zero,mul_one] at hh
    exact_mod_cast (show (1:ℝ) ≤ startPower N d by linarith)
  have he : ∃ i, N < 8*powerIndex N d i := by
    refine ⟨N, (Nat.lt_two_pow_self).trans_le ?_⟩
    unfold powerIndex
    exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨Nat.find he,fun i hi => ⟨(power_start hd N i).1,(power_start hd N i).2,
    not_lt.mp (Nat.find_min he hi)⟩,Nat.find_spec he⟩

theorem log_powers (hd : 1 ≤ d) (hn : 1 ≤ N) (hm : N < 8*powerIndex N d m) :
    Cuts.ell N d ≤ 13+2*(m:ℝ) := by
  have hd0 := zero_lt_one.trans_le hd
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ max d √(N:ℝ) := hd.trans (le_max_left _ _)
  have hpos := zero_lt_one.trans_le ht
  have hx : (startPower N d:ℝ) ≤ 8*max d √(N:ℝ) := by
    unfold startPower
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (power_upper (show 1 ≤ 4*max d √(N:ℝ) by linarith)).trans_eq (by ring)
  have h1 : (N:ℝ) ≤ 2^(m+6)*max d √(N:ℝ) := by
    have hh : (N:ℝ) < 8*(startPower N d * (2:ℝ)^m) := by
      unfold powerIndex at hm;exact_mod_cast hm
    rw [pow_add]
    linarith only [hh,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (2:ℝ)^m)]
  have h2 := Real.log_le_log hn0 h1
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at h2
  have h3 := mul_le_mul_of_nonneg_left Cuts.log_two (show 0 ≤ (m:ℝ)+6 by positivity)
  unfold Cuts.ell
  rw [log_div hn0.ne' hd0.ne',add_comm 1,←le_sub_iff_add_le]
  apply max_le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  rcases le_total d √(N:ℝ) with h|h
  · rw [max_eq_right h,log_sqrt hn0.le] at h2
    linarith [log_nonneg hd]
  · rw [max_eq_left h] at h2
    linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem dyadic_integral (hn : N ≤ n) (hN : 1 ≤ N) (hk : (K:ℝ) ≤ √(N:ℝ)) (hd : 1 ≤ d)
    (ha : 0 ≤ A) (hf : IntervalIntegrable f volume 0 (2*radius n K))
    (hu : ∀ u ∈ Set.Icc 0 (2*radius n K), 0 ≤ f u)
    (hg : ∀ j, InRing N d j → DyadicRadius j → A ≤ ∫ u in gridline K j..gridline K (2*j), f u) :
    (Cuts.ell N d - 13)/2*A ≤ ∫ u in (0:ℝ)..2*radius n K, f u := by
  obtain ⟨m,hh,hb⟩ := limit_power hd N
  have hr := positive_radius n K
  apply (mul_le_mul_of_nonneg_right
    (show (Cuts.ell N d - 13)/2 ≤ m by linarith [log_powers hd hN hb]) ha).trans
  apply sum_lower hf (by positivity) hu (fun i => gridline K (powerIndex N d i))
  intro i hi
  rw [double_power]
  exact ⟨by unfold gridline;positivity,grid_le (by omega) K,
    (ring_bounds hn hk hd (hh i hi)).2.2.1.trans (by linarith),hg _ (hh i hi) (dyadic_index N i d)⟩

end Mimics.Endpoint
