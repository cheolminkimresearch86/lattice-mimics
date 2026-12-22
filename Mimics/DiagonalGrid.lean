module

public import Mimics.DiagonalSinc
public import Mimics.TheoremA

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Wide
set_option maxHeartbeats 800000

open Work2
variable {a b : ℝ} {ha : 0 < a} {θ : ℝ} {N : Counts}

def probe (g : Envelope b a) (k : ℤ) := diagonal a⁻¹ (g.test (a*k) 1)

theorem position (l : (grid ha θ N).Label) : ∃ j, l.1 = site a θ j := by
  have hm : l.1 ∈ Set.range (site a θ) := by
    by_contra h
    have hv := l.2.isLt
    have h0 := grid_off ha θ N h
    omega
  obtain ⟨j,hj⟩ := hm
  exact ⟨j,hj.symm⟩

theorem edge_value (l : Fin 2 ↪ (grid ha θ N).Label) :
    sineKernel (a⁻¹ * ((l 0).1 - (l 1).1)) =
      if (l 0).1 = (l 1).1 then 1 else 0 := by
  obtain ⟨u,hu⟩ := position (l 0)
  obtain ⟨v,hv⟩ := position (l 1)
  rw [hu,hv,show a⁻¹ * (site a θ u - site a θ v) = ((u-v:ℤ):ℝ) by
    simp only [site,←mul_sub,add_sub_add_right_eq_sub,inv_mul_cancel_left₀ ha.ne',Int.cast_sub]]
  simp only [sineKernel_int,sub_eq_zero,(site_inj ha θ).eq_iff]

theorem probe_nn (g : Envelope b a) (k : ℤ) (l : Fin 2 ↪ (grid ha θ N).Label) :
    0 ≤ (probe g k (fun i => (l i).1)).re := by
  rw [probe,diagonal_apply,edge_value,g.test_apply]
  split
  · simp only [Complex.ofReal_one,mul_one,Complex.ofReal_re]
    exact prod_nonneg fun _ _ => g.nn _
  · simp

theorem probe_zero (g : Envelope b a) (k : ℤ) (hn : ∀ j, N j ≤ 1) :
    (grid ha θ N).factorialSum (probe g k) = 0 := by
  unfold Config.factorialSum
  trans ∑' _ : Fin 2 ↪ (grid ha θ N).Label, (0:ℂ)
  swap
  · simp
  apply tsum_congr
  intro l
  have hi := ((grid ha θ N).simple_iff_position_injective).mp
    ((grid_simple_iff ha θ N).mpr hn)
  have hd : (l 0).1 ≠ (l 1).1 := fun h => zero_ne_one (l.injective (hi h))
  rw [probe,diagonal_apply,edge_value,ite_eq_right hd,Complex.ofReal_zero,mul_zero]

theorem detect (g : Envelope b a) (k : ℤ) (ht : θ ∈ Set.Ico (0:ℝ) 1)
    (hs : Summable (fun l : Fin 2 ↪ (grid ha θ N).Label => probe g k (fun i => (l i).1)))
    (hz : ((grid ha θ N).factorialSum (probe g k)).re = 0) : N k ≤ 1 := by
  by_contra! hn
  have hm : 2 ≤ (grid ha θ N).mult (site a θ k) := by rw [grid_at];exact hn
  let l : Fin 2 ↪ (grid ha θ N).Label :=
    ⟨fun i => ⟨site a θ k,Fin.castLE hm i⟩,fun _ _ he => Fin.ext
      (congrArg (fun t : (grid ha θ N).Label => t.2.val) he)⟩
  have hpos : 1 ≤ (probe g k (fun i => (l i).1)).re := by
    rw [probe,diagonal_apply,edge_value,ite_eq_left (show (l 0).1 = (l 1).1 from rfl),g.test_apply,
      Complex.ofReal_one,mul_one,Complex.ofReal_re]
    rw [Fin.prod_univ_two]
    apply one_le_mul_of_one_le_of_one_le <;> apply g.cover <;> change |site a θ k - a * k| ≤ a
    all_goals
      rw [site,mul_add,add_sub_cancel_left,abs_of_nonneg (mul_nonneg ha.le ht.1)]
      exact mul_le_of_le_one_right ha.le ht.2.le
  have he : Summable (fun l : Fin 2 ↪ (grid ha θ N).Label => (probe g k (fun i => (l i).1)).re) :=
    Summable.of_norm_bounded hs.norm (fun _ => Complex.abs_re_le_norm _)
  rw [Config.factorialSum,Complex.re_tsum hs] at hz
  exact one_ne_zero (le_antisymm ((hpos.trans (he.le_tsum l (fun i _ => probe_nn g k i))).trans_eq hz)
    zero_le_one)

end Mimics.Wide
