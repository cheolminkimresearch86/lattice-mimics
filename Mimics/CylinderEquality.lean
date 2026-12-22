module

public import Mimics.WindowLimit

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {I D E S W V : Finset ℤ} {A : Finset (Finset ℤ)}
variable {U g χ F : ℤ → ℝ} {u : Finset ℤ → ℤ → ℝ}

variable {a θ B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}

theorem binary_by_cylinders [IsProbabilityMeasure Q] (hp : Sampled a P)
    (h : ∀ I : Finset ℤ, ∀ D : Set Counts, MeasurableSet D → Reads I D → P.real D ≤ Q.real D) :
    Q = P := by
  let _ := hp.1
  have he (I : Finset ℤ) (D : Set Counts) (hd : MeasurableSet D) (hr : Reads I D) :
      Q D = P D := by
    have hc := h I Dᶜ hd.compl (fun N M he => not_congr (hr N M he))
    rw [measureReal_compl hd,measureReal_compl hd,probReal_univ,probReal_univ] at hc
    exact (measureReal_eq_measureReal_iff).mp (le_antisymm (by linarith) (h I D hd hr))
  apply Binary.sampled_unique _ hp
  refine ⟨inferInstance,ae_all_iff.mpr fun i => ?_,fun S => ?_⟩
  · have hm : MeasurableSet {N : Counts | N i ≤ 1} :=
      measurableSet_le (measurable_pi_apply i) measurable_const
    have hx := he {i} _ hm (fun N M hn => by simp [hn i (mem_singleton_self _)])
    rw [ae_iff_prob_eq_one (measurableSet_setOfPred.mp hm),hx]
    exact (ae_iff_prob_eq_one (measurableSet_setOfPred.mp hm)).mp
      (hp.2.1.mono fun _ hN => hN i)
  · have hx := he S _ (Binary.occupied_meas S) (fun N M hN => by
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hN j hj])
    exact (congrArg ENNReal.toReal hx).trans (hp.2.2 S)

structure Windows (a θ B : ℝ) (P : Measure Counts) (μ : ProbabilityMeasure Deck) where
  scale : ℕ → ℝ
  top : Tendsto scale atTop atTop
  v : ℕ → ℤ → ℝ
  prob : ∀ n, ProbCut (v n)
  full : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 1)
  band : ∀ᶠ n in atTop, BandSeq a θ B (v n)
  domain : ℕ → Finset ℤ
  mesh : ∀ᶠ n in atTop, (∀ i ∈ domain n, |(i:ℝ)| ≤ 2*scale n) ∧ (domain n).card ≤ 5*scale n
  family : ℕ → Finset (Finset ℤ)
  tests : ∀ᶠ n in atTop, ∀ S ∈ family n, ∃ F, WindowTest a θ B (scale n) (domain n) S F
  high : Tendsto (fun n => (retained P μ (v n)).real (patterns (family n))ᶜ) atTop (𝓝 0)

theorem windows_unique [IsProbabilityMeasure Q] (hB : 0 < B) (h : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hq : Mimic B (fixed ha θ Q)) (hμ : Fair μ)
    (w : Windows a θ B P μ) : Q = P := by
  let _ := hp.1
  apply binary_by_cylinders hp
  intro I D hd hr
  have p := local_limit (means hB (sampled_mimic hp ha h θ)) hμ w.prob w.full hd hr
  have q := local_limit (means hB hq) hμ w.prob w.full hd hr
  have h0 := ((tendsto_pow_atTop (by decide : (17:ℕ) ≠ 0)).comp w.top).const_div_atTop (2700:ℝ)
  have hh := (q.add h0).add w.high
  rw [add_zero,add_zero] at hh
  apply le_of_tendsto_of_tendsto p hh
  filter_upwards [w.top.eventually (eventually_ge_atTop 2),w.band,w.mesh,w.tests] with n hn hb hw ht
  choose! u hu using ht
  exact one_window hn hw.1 hw.2 hB h hp hq hμ (w.prob n) hb hu _

end Mimics.Pattern
