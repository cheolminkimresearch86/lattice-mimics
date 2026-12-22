module

public import Mimics.AverageRisk

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle Filter MeasureTheory
variable {M N L n : ℕ} {c p H ρ : ℝ}
theorem cycle_cut (h : Size N M) (hl : L ≤ M) (he : M%2 = 0)
    (hh : 1 ≤ H) (hH : H ≤ √(N:ℝ)) (hb : |rate M L-ρ| * N ≤ 1) (hp : 0 < p)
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
  apply average_risk (N:=N) (base_law B) hh R F
  · intro i hi
    have hu := one_cut h hl he (hx i hi) hb hp (hd _ (hx i hi))
    exact hu.trans (tilted_E B (tiltAt h hl (N+i) H p) (fun T => ind (A' T))).le
  · intro i hi j hj
    exact mixed_moment h hl p (hx i hi) (hx j hj)

theorem cycle_many {a : ℝ} {P : Measure Counts} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hp : Sampled a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ N : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ ρ : ℝ, |rate (period m) (modes a m)-ρ| * N ≤ 1 →
      cutProbability H ≤ Pr (prob (period m) (modes a m)) (Admits N H ρ c 10000) := by
  obtain ⟨p,c,k,hp',hc,hk,ht⟩ := lemma_7_2 ha hp
  refine ⟨c*p^2/256,by positivity,?_⟩
  intro H hh
  have hu : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [drift_good hp' hc hk,hu.eventually (eventually_ge_atTop H),
    eventually_ge_atTop 4] with N hd hH hN
  filter_upwards [ht,eventually_ge_atTop (100*N)] with m htm hm
  have h : Size N (period m) := ⟨hN,by unfold period;omega⟩
  intro ρ hb
  exact cycle_cut h (modes_lt ha m).le (by unfold period;omega) hh hH hb hp'
    (fun n hn => hd _ _ n h _ (htm N h) H hn)

end Mimics.Cuts
