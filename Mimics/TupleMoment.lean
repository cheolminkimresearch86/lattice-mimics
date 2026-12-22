module

public import Mimics.CountWeak
public import Mimics.BoundedGrid

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

open Work2.Model.Config Sampling
variable {r t : ℕ} {C : ℝ} {μ : ℕ → Law} {ν : Law} {Q : Measure Counts}

theorem mult_le_max (u : Sites r) (N : Counts) (k : ℕ) (h : ∀ i, N (u i) ≤ k) :
    multiplicity N u ≤ k^r := by
  let E := {l : Fin r ↪ GridLabels N // SitePattern N l = u}
  have hk (p : E) (i : Fin r) : N (p.val i).1 ≤ k := by
    have he : (p.val i).1 = u i := congrFun p.property i
    rw [he]
    exact h i
  let e (p : E) (i : Fin r) := Fin.castLE (hk p i) (p.val i).2
  have hi : Function.Injective e := by
    intro l m he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have hj : (l.val i).1 = (m.val i).1 := congrFun (l.property.trans m.property.symm) i
    apply Sigma.ext hj
    exact (Fin.heq_ext_iff (congrArg N hj)).mpr (congrArg Fin.val (congrFun he i))
  have hg := Nat.card_le_card_of_injective e hi
  unfold E at hg
  rw [pattern_card] at hg
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,multiplicity] using hg

theorem mult_power (hr : 0 < r) (u : Sites r) (N : Counts) (t : ℕ) :
    (multiplicity N u:ℝ)^t ≤ ∑ i, (N (u i):ℝ)^(r*t) := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨i,hi,hm⟩ := univ.exists_max_image (fun j => N (u j)) univ_nonempty
  refine le_trans ?_ (single_le_sum (f:=fun j => (N (u j):ℝ)^(r*t)) (fun _ _ => by positivity) hi)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast mult_le_max u N _ (fun j => hm j (mem_univ j))) _

theorem mult_est (hr : 0 < r) (h : Moment Q (r*t) C) (u : Sites r) :
    Integrable (fun N => (multiplicity N u:ℝ)^t) Q ∧
    (∫ N, (multiplicity N u:ℝ)^t ∂Q) ≤ r*C := by
  have hi := integrable_finsetSum univ (fun i _ => (h (u i)).1)
  have hg : Integrable (fun N => (multiplicity N u:ℝ)^t) Q := by
    refine hi.mono' ((Quad.mult_cont u).pow t).aestronglyMeasurable (ae_of_all _ fun N => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mult_power hr u N t
  refine ⟨hg,(integral_mono hg hi (fun N => mult_power hr u N t)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h (u i)).1)]
  simpa using (sum_le_sum (s:=univ) fun i _ => (h (u i)).2)

def coeff (Q : Measure Counts) (u : Sites r) := ∫ N, (multiplicity N u:ℝ) ∂Q

theorem coeff_bound (hr : 0 < r) (h : Moment Q r C) (u : Sites r) :
    Integrable (fun N => (multiplicity N u:ℝ)) Q ∧ ‖coeff Q u‖ ≤ r*C := by
  have he := mult_est (t:=1) hr (by simpa using h : Moment Q (r*1) C) u
  simp only [pow_one] at he
  rw [coeff,Real.norm_of_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _))]
  exact he

theorem coeff_limit (hr : 0 < r) (ht : Tendsto μ atTop (𝓝 ν)) (hb : Bounds μ) (u : Sites r) :
    Tendsto (fun n => coeff (μ n) u) atTop (𝓝 (coeff ν u)) := by
  obtain ⟨C,hc,hu⟩ := hb (r*2) (by omega)
  exact weak_moment ht (Quad.mult_cont u) (mul_nonneg (Nat.cast_nonneg r) hc)
    (hu.mono fun _ hn => mult_est hr hn u)

end Mimics.Stability
