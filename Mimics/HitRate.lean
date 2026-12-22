module

public import Mimics.EnergyBill

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

open MeasureTheory Filter Topology

variable {a p β A δ ε γ B u : ℝ}

def charge (M L t : ℕ) (δ : ℝ) :=
  ((t:ℝ)/L * (1-t/(L:ℝ)) * ((L+1:ℝ)/M) / 3 - 4*δ)*π^2

def rate (a p : ℝ) := a*p*(1-p)*π^2/6

theorem charge_margin (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ < a*p*(1-p)/24) :
    ∀ᶠ i : ℕ in atTop, rate a p ≤ charge (size a (i+1)) (i+1) (kept p (i+1)) δ := by
  have h := scheme ha hp
  have hz : Tendsto (fun i => 1/(size a (i+1):ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp h.top
  have he := h.lr.add hz
  rw [add_zero] at he
  have hf : Tendsto (fun i => charge (size a (i+1)) (i+1) (kept p (i+1)) δ) atTop
      (𝓝 ((p*(1-p)*a/3-4*δ)*π^2)) := by
    simp only [charge,add_div]
    exact ((((h.tr.mul (tendsto_const_nhds.sub h.tr)).mul he).div_const _).sub_const _).mul_const _
  exact hf.eventually (le_mem_nhds (by
    unfold rate
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)))

structure StrongCircle (M L H : ℕ) (c : ℝ) (w : (Fin L → Fin M) → ℝ) : Prop where
  grid : 0 < M
  count : 0 < L
  cols : L ≤ M
  even : M%2 = 0
  width : L-1+H < M
  nn : ∀ z, 0 ≤ w z
  mass : ∑ z, w z = 1
  cap : ∀ z, w z ≠ 0 → ∀ j, occ z j ≤ 2
  tests : ∀ r, ∀ m : Fin r → ℤ, (∀ i, |m i| ≤ H) →
      (∑ z, (w z : ℂ) * factorialTest m z) =
        ∑ z : Fin L → Fin M, (ordered (prob M L) z : ℂ) * factorialTest m z
  gain : c*L ≤ ∑ z, w z * pairs z

theorem strong_of_rule (hm : 0 < M) (hs : 0 < s) (hl : t+s ≤ M) (he : M%2=0)
    (hw : t+s-1+H < M) {V : (Fin t → Fin M) → Fin M → ℝ}
    (hv : ∀ x, Rule H s x (V x)) {c : ℝ}
    (hg : c*(t+s:ℕ) ≤ meanPairs s V) :
    ∃ w, StrongCircle M (t+s) H c w := by
  let e := splice M t s
  let w (z : Fin (t+s) → Fin M) := joint V (e.symm z).1 (e.symm z).2
  have h (x : Fin t → Fin M) (y : Fin s → Fin M) : w (Fin.append x y) = joint V x y := by
    change joint V (e.symm (e (x,y))).1 (e.symm (e (x,y))).2 = _
    rw [e.symm_apply_apply]
  obtain ⟨hn,hh,hc,_,ht⟩ := lemma_5_1 hm hl hv
  refine ⟨w,hm,by omega,hl,he,hw,fun z => hn _ _,?_,?_,?_,?_⟩
  · rw [split_sum];simp only [h];exact hh
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    change w (Fin.append x y) ≠ 0 → _
    rw [h]
    exact hc x y
  · intro r m hb
    rw [split_sum];simp only [h];exact ht r m hb
  · rw [split_sum];simp only [h];exact hg

theorem strong_of_data (hf : CircleData M t s H β A δ ε)
    (he : 0 < ε) (hL : 1 < t+s) (hr : u ≤ charge M (t+s) t δ) :
    ∃ w, StrongCircle M (t+s) H (2*ε*u) w := by
  obtain ⟨hm,hs,hl,hev,hw,hc,V,hv,hg⟩ := hf
  obtain h := energy_bill hm hl hL hs hc
  refine strong_of_rule hm hs hl hev hw hv (le_trans ?_ hg)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans h) (by positivity)

end Mimics.Quad
