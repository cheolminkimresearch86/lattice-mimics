module

public import Mimics.OddFrequency
public import Mimics.Bridges
public import Mimics.ScalarTests

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Thin Frequency MeasureTheory Filter Topology
variable {a B p β γ : ℝ} {L : ℕ}

def size (a : ℝ) (L : ℕ) := 2 * ⌈L / (2*a)⌉₊
def kept (p : ℝ) (L : ℕ) := ⌊p*L⌋₊
def band (B : ℝ) (L : ℕ) := ⌈B*L⌉₊-1
def degree (B p : ℝ) (L : ℕ) := band B L + (L - kept p L) - 1

theorem size_even (a : ℝ) (L : ℕ) : size a L % 2 = 0 := by unfold size; omega

theorem size_lower (ha : 0 < a) (L : ℕ) : (L:ℝ) ≤ a * size a L := by
  have h := (div_le_iff₀ (by positivity : 0 < 2*a)).mp (Nat.le_ceil (L / (2*a)))
  unfold size
  push_cast
  linarith

theorem large_grid (ha : a ∈ Set.Ioo (0:ℝ) 1) (hL : 0 < L) : L < size a L := by
  have h := size_lower ha.1 L
  have hm : (0:ℝ) < size a L := pos_of_mul_pos_right ((by positivity : (0:ℝ) < L).trans_le h) ha.1.le
  exact_mod_cast h.trans_lt (mul_lt_of_lt_one_left hm ha.2)

theorem kept_lt (hp : p ∈ Set.Ioo (0:ℝ) 1) (hL : 0 < L) : kept p L < L :=
  (Nat.floor_lt (mul_nonneg hp.1.le (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (by positivity) hp.2)

theorem band_lt (hb : 0 < B) (hL : 0 < L) : (band B L:ℝ) < B*L := by
  have h : 0 < B*L := by positivity
  rw [band,Nat.cast_sub (show 1 ≤ ⌈B*L⌉₊ from Nat.ceil_pos.mpr h),Nat.cast_one]
  linarith [Nat.ceil_lt_add_one h.le]

theorem band_spec (hb : 0 < B) (hL : 0 < L) (m : ℤ) :
    |m| ≤ (band B L : ℤ) ↔ |(m:ℝ)| < B*L := by
  constructor
  · intro h
    exact lt_of_le_of_lt (by exact_mod_cast h) (band_lt hb hL)
  · intro h
    have h1 : (m.natAbs:ℝ) < B*L := by simpa using h
    have h2 : m.natAbs < ⌈B*L⌉₊ := Nat.lt_ceil.mpr h1
    have hu : m.natAbs ≤ band B L := Nat.le_sub_one_of_lt h2
    simpa using (show (m.natAbs:ℤ) ≤ band B L by exact_mod_cast hu)

theorem room (ha : 0 < a) (hb : 0 < B) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hw : a*(1+B) < 1) (hs : β < 1-2*(B+1-p)*a-10*γ) (hL : 0 < L) :
    L-1+band B L < size a L ∧
    (degree B p L:ℝ) < (size a L:ℝ)/2 - β * size a L / 2 - 5 * γ * size a L := by
  have hm := size_lower ha L
  have hm' : (0:ℝ) < size a L := pos_of_mul_pos_right
    ((by positivity : (0:ℝ) < L).trans_le hm) ha.le
  have hu := band_lt hb hL
  constructor
  · have h : (L:ℝ) + band B L < (size a L:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hm hb.le,mul_lt_mul_of_pos_right hw hm']
    have : L + band B L < size a L := by exact_mod_cast h
    omega
  · have ht := kept_lt hp hL
    have h : (degree B p L:ℝ) < (B+1-p)*L := by
      rw [degree,Nat.cast_sub (show 1 ≤ band B L + (L-kept p L) by omega),
        Nat.cast_add,Nat.cast_sub ht.le,Nat.cast_one]
      linarith [show p*L < kept p L + (1:ℝ) from Nat.lt_floor_add_one _]
    apply h.trans_le
    have hd : 0 ≤ B+1-p := by linarith [hp.2]
    linarith [mul_le_mul_of_nonneg_left hm hd, mul_lt_mul_of_pos_right hs hm']

theorem ratio (ha : 0 < a) :
    Tendsto (fun L : ℕ => L / (size a L:ℝ)) atTop (𝓝 a) := by
  have hl := (tendsto_nat_ceil_mul_div_atTop (by positivity : (0:ℝ) ≤ (2*a)⁻¹)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (hl.const_mul 2).inv₀ (by positivity)
  rw [show (2 * (2*a)⁻¹)⁻¹ = a by field_simp] at h
  have he (x : ℝ) : (2*a)⁻¹ * x = x/(2*a) := by ring
  simpa only [size,Function.comp_def,he,← mul_div_assoc,inv_div,Nat.cast_mul,Nat.cast_ofNat] using h

theorem scheme (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    Scheme (fun n => size a (n+1)) Nat.succ (fun n => kept p (n+1)) a p := by
  have hl (n : ℕ) : n+1 < size a (n+1) := large_grid ha (Nat.succ_pos n)
  have hn : Tendsto Nat.succ atTop atTop := tendsto_add_atTop_nat 1
  exact ⟨ha.1,hp.1,fun n => (Nat.succ_pos n).trans (hl n),fun n => (hl n).le,
    fun n => (kept_lt hp (Nat.succ_pos n)).le,
    tendsto_atTop_mono (fun n => (hl n).le) hn,(ratio ha.1).comp hn,
    (tendsto_nat_floor_mul_div_atTop hp.1.le).comp (tendsto_natCast_atTop_atTop.comp hn)⟩

end Mimics.Quad
