module

public import Mimics.HoleFactors

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole
open Work2 Real
open scoped FourierTransform

/-- k and l count undivided factors. Each side has one additional sinc. -/
structure Split (B L : ℝ) where
  d : ℝ
  s : ℝ
  k : ℕ
  l : ℕ
  hd : 0 < d
  hs : 0 < s
  gap : s < L
  period : d*(((k+l:ℕ):ℝ)+2)*s = 1
  vector : (k+1)*d < 1
  test : (l+1)*d < B

theorem split_exists {B L : ℝ} (hb : 0 < B) (hl : 1/(1+B) < L) : Nonempty (Split B L) := by
  have hh := (div_lt_iff₀ (by positivity : 0 < 1+B)).mp hl
  have hp : 0 < L := lt_trans (by positivity) hl
  have hz : 0 < L*(1+B)-1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (max (2/B) (3*L/(L*(1+B)-1))))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hm₂
  have hm0 : 0 < (m:ℝ) := by linarith
  have h2 : 2 ≤ m := by exact_mod_cast hm₁.le
  have hb' := (div_lt_iff₀ hb).mp hu
  let p := ⌊(m:ℝ)*B⌋₊
  have hp2 : 2 ≤ p := Nat.le_floor (by push_cast;linarith)
  have hp' : (p:ℝ) ≤ m*B := Nat.floor_le (by positivity)
  have hp'' : (m:ℝ)*B < p+1 := Nat.lt_floor_add_one _
  let k := m-2
  let l := p-2
  have hk : (k:ℝ) = m-2 := by simp [k,Nat.cast_sub h2]
  have he : (l:ℝ) = p-2 := by simp [l,Nat.cast_sub hp2]
  let N := ((k+l:ℕ):ℝ)+2
  have hn : 0 < N := by dsimp [N];positivity
  have hN : N = (m:ℝ) + p - 2 := by unfold N;push_cast;linarith
  refine ⟨⟨1/m,m/N,k,l,by positivity,by positivity,(div_lt_iff₀ hn).mpr ?_,?_,?_,?_⟩⟩
  · rw [hN]
    nlinarith only [(div_lt_iff₀ hz).mp hv,mul_lt_mul_of_pos_left hp'' hp]
  · change 1/(m:ℝ)*N*(m/N) = 1
    field_simp
  · rw [← mul_div_assoc,div_lt_iff₀ hm0]
    linarith
  · rw [← mul_div_assoc,div_lt_iff₀ hm0]
    linarith


end Mimics.Hole
