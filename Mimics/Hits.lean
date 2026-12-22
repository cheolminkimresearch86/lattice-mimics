module

public import Mimics.HitRate

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

open Filter Topology MeasureTheory

variable {a B p β γ r δ : ℝ} {P : Measure Counts}

theorem hits_reserved (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : Reserved a B p β γ r)
    (hd : 0 < δ) (hd' : δ < a*p*(1-p)/24) :
    ∃ A, 2 ≤ A ∧ 0 < epsilon a A γ ∧ 0 < rate a p ∧
    ∀ᶠ i : ℕ in atTop, ∃ w, StrongCircle (size a (i+1)) (i+1) (band B (i+1))
      (2 * epsilon a A γ * rate a p) w := by
  obtain ⟨A,hA,hu⟩ := good_reserved ha hr hd
  have he := epsilon_pos ha.1 A γ
  have hp := hr.1
  have hn : 0 < rate a p := by
    have := ha.1
    have := hp.1
    have := sub_pos.mpr hp.2
    unfold rate
    positivity
  refine ⟨A,hA,he,hn,?_⟩
  have hs := scheme ha hp
  filter_upwards [hu,hs.lr.eventually (le_mem_nhds (show a/2 < a by linarith [ha.1])),
    charge_margin ha hp hd',eventually_gt_atTop (0:ℕ)] with i hi hq hC hi'
  have hk := kept_lt hp (Nat.succ_pos i)
  have hc := hs.col i
  have hL := Nat.add_sub_of_le hk.le
  obtain ⟨h1,h2⟩ := hr.2.2.2.2.2 (i+1) (Nat.succ_pos i)
  have h : CircleData (size a (i+1)) (kept p (i+1)) (i+1-kept p (i+1)) (band B (i+1))
      β A δ (epsilon a A γ) := by
    refine ⟨hs.pos i,Nat.sub_pos_of_lt hk,by rw [hL];exact hc,size_even _ _,by rw [hL];exact h1,
      by rw [hL];exact hi,?_⟩
    exact perturbation ha.1 (by omega) (by rw [hL];exact hc) (by rw [hL];exact hq)
      (size_even _ _) hr.2.1 hA h2
  have hh := strong_of_data h he (by omega) (u:=rate a p) (by rw [hL]; exact hC)
  rw [hL] at hh
  exact hh

theorem hits (ha : 0 < a) (ha' : a < 1) (hb : 0 < B)
    (hp : Sampled a P) (h : a * B < threshold P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      ∃ w, StrongCircle (size a (i+1)) (i+1) (band B (i+1)) c w := by
  obtain ⟨_,_,p,β,γ,r,hr⟩ := reserve ha ha' hb hp h
  have : 0 < a*p*(1-p)/24 :=
    div_pos (mul_pos (mul_pos ha hr.1.1) (sub_pos.mpr hr.1.2)) (by norm_num)
  obtain ⟨A,_,he,hp',hh⟩ := hits_reserved ⟨ha,ha'⟩ hr (half_pos this) (half_lt_self this)
  exact ⟨_,mul_pos (mul_pos two_pos he) hp',hh⟩

end Mimics.Quad
