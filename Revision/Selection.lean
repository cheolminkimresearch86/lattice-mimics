module
public import Revision.Budget
public import Revision.Stock
public import Mimics.SevenProbability
public import Mimics.CutSelection

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 1200000
open Mimics.Cycle Filter MeasureTheory
variable {M N L n : ℕ} {c p H ρ : ℝ}
theorem cycle_cut_eighth (h : Size N M) (hl : L ≤ M) (he : M%2 = 0)
    (hh : 1 ≤ H) (hH : H ≤ √(N:ℝ)) (hb : |Cuts.rate M L-ρ| * N ≤ 1) (hp : 0 < p)
    (hd : ∀ n, Large N n H →
      Pr (distAt h hl n H p) (fun x => ¬ Gain N n H c (signal h hl n H p x.1)) ≤ 1/4) :
    cutProbability H ≤ Pr (prob M L) (Admits N H ρ c 10000) := by
  let B := exposure h hl
  let A' : Finset (Fin M) → Prop := Admits N H ρ c 10000
  let F := fun x : Scene M (Cand N) × (Cand N → Bool) => A' (B.read x.1 x.2)
  let R := fun i : ℕ => risk B (tiltAt h hl (N+i) H p)
  have heq : Pr (prob M L) A' = Pr (base B) F := by
    change E _ (fun T => ind (A' T)) = E _ (fun x => ind (F x))
    rw [base,mixE];exact (B.source _).symm
  rw [heq]
  have hx (i) (hi : i ∈ range (N+1)) : Large N (N+i) H :=
    ⟨by omega,by rw [mem_range] at hi;omega,hh,hH⟩
  apply average_risk_eighth (N:=N) (base_law B) hh R F
  · intro i hi
    have hu := one_cut h hl he (hx i hi) hb hp (hd _ (hx i hi))
    exact hu.trans (tilted_E B (tiltAt h hl (N+i) H p) (fun T => ind (A' T))).le
  · intro i hi j hj
    exact integrated_eighth h hl p (hx i hi) (hx j hj)

theorem cycle_many_eighth {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ ρ : ℝ, |Cuts.rate (period m) (modes a m)-ρ| * N ≤ 1 →
      cutProbability H ≤ Pr (prob (period m) (modes a m)) (Admits N H ρ c 10000) := by
  obtain ⟨c,k,hc,hk,ht⟩ := stock_reserve ha hp
  let p := reserve
  have hp' : 0 < p := reserve_pos
  refine ⟨c*p^2/256,by positivity,?_⟩
  intro H hh
  have hu : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [drift_good hp' hc hk,hu.eventually (eventually_ge_atTop H),
    eventually_ge_atTop 4] with N hd hH hN
  filter_upwards [ht,eventually_ge_atTop (100*N)] with m htm hm
  have h : Size N (period m) := ⟨hN,by unfold period;omega⟩
  intro ρ hb
  exact cycle_cut_eighth h (modes_lt ha m).le (by unfold period;omega) hh hH hb hp'
    (fun n hn => hd _ _ n h _ (htm N h) H hn)

open Mimics.Cycle Filter MeasureTheory Topology
variable {a : ℝ} {P : Measure Counts}
theorem eventual_cycle_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      cutProbability H ≤ Pr (prob (period m) (modes a m)) (Admits N H (rho P) c 10000) := by
  obtain ⟨c,hc,h⟩ := cycle_many_eighth ha hp
  refine ⟨c,hc,?_⟩
  intro H hh
  filter_upwards [h H hh] with N hn
  have ht := (((cut_rate_limit ha hp).sub_const (rho P)).abs.mul_const (N:ℝ))
  rw [sub_self,abs_zero,zero_mul] at ht
  filter_upwards [hn,ht.eventually (gt_mem_nhds zero_lt_one)] with m hm hm'
  exact hm (rho P) (le_of_lt hm')

open Mimics.Cover Mimics.Cycle MeasureTheory Filter Topology
open scoped Classical
variable {N : ℕ} {a H ρ c C : ℝ} {P : Measure Counts}
theorem chosen_many_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real {X | Chosen N H (rho P) c 10000 X} := by
  obtain ⟨c,hc,h⟩ := eventual_cycle_eighth ha hp
  refine ⟨c,hc,?_⟩
  intro H hH
  filter_upwards [h H hH] with N hN
  exact ge_of_tendsto (cut_limit ha hp) hN

open Filter MeasureTheory
variable {N n : ℕ} {a H ρ c C : ℝ} {P : Measure Counts} {X : Counts}
theorem lemma_7_1_eighth (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop,
      exp (-4*H^2)/12 ≤ P.real {X | Selection N H (rho P) c C X} := by
  obtain ⟨c,hc,h⟩ := chosen_many_eighth ha hp
  refine ⟨c,10000,hc,by norm_num,?_⟩
  intro H hH
  filter_upwards [h H hH,eventually_pair (Gaps.rho_pos ha hp)] with N hN hP
  have := hp.1
  apply hN.trans
  refine measureReal_mono ?_
  rintro X ⟨n,hn,hu,hd⟩
  exact ⟨n,hn,hu,realize_cut hn hd (hP _ hn hu _ _ X hd)⟩


end Mimics.Seven
