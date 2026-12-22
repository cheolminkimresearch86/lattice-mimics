module

public import Mimics.RateContinuity

@[expose] public section
noncomputable section
namespace Mimics.Frequency
open MeasureTheory Filter Topology Mimics.Gaps Mimics.Parity Mimics.Binary
variable {P : Measure Counts}

open Finset Mimics.Cover Mimics.Cycle Mimics.Thin
variable {m l r : ℕ}

theorem lift_read (hm : 0 < m) (S : Finset (Fin m)) :
    readBits (sites m) (Binary.lift hm S) = S := by
  have hu (i : Fin m) : residue hm (sites m i) = i := by
    ext
    apply Int.ofNat_inj.mp
    rw [residue_val,sites, Int.emod_eq_of_lt (by omega) (by omega)]
  ext i
  simp [readBits,Binary.lift,hu]

theorem periodic_local (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) (T : Finset (Fin m)) :
    localLaw ((law hm l r).map encode) (sites m) T = Thin.dist m l r T := by
  classical
  rw [local_bits,law_event hm hl ht]
  simp [cylinder,lift_read,Finset.sum_filter]

def cyclic (m l r : ℕ) : ℝ :=
  ∑ T, Thin.dist m l r T * circuit (read m T)

theorem cycle_vs_line (s : List Bool) :
    (line s : ℝ) ≤ circuit s ∧ (circuit s : ℝ) ≤ line s + 1 := by
  cases s with
  | nil => simp [circuit,line,steps_nil,edge]
  | cons x l => exact_mod_cast closing_cost x l

theorem periodic_mean (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) :
    mean ((law hm l r).map encode) m ≤ cyclic m l r ∧
    cyclic m l r ≤ mean ((law hm l r).map encode) m + 1 := by
  let _ := (periodic_bits hm hl ht).pr
  rw [mean_formula]
  simp_rw [periodic_local hm hl ht]
  have h := fixed_dist hm hl ht
  refine ⟨sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
    (cycle_vs_line _).1 (h.nn T),?_⟩
  calc
    _ ≤ ∑ T, Thin.dist m l r T * ((line (read m T) : ℝ)+1) :=
      sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (cycle_vs_line _).2 (h.nn T)
    _ = _ := by simp_rw [mul_add,mul_one]; rw [sum_add_distrib,h.norm]

theorem cyclic_error (hm : 0 < m) (hl : l ≤ m) (ht : r ≤ l) :
    |cyclic m l r / m - rho ((law hm l r).map encode)| ≤ 1/(m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h := periodic_mean hm hl ht
  have g := mean_error (periodic_bits hm hl ht) m
  rw [abs_le]
  constructor <;> field_simp <;> linarith

variable {M L t : ℕ → ℕ} {a p : ℝ}

theorem cyclic_limit (h : Scheme M L t a p) {R : Measure Ω} (g : Retained a p R)
    (hs : R.map (move 1) = R) :
    Tendsto (fun i => cyclic (M i) (L i) (t i) / M i) atTop
      (𝓝 (rho (R.map encode))) := by
  have ht := periodic_limit h g hs
  have hz : Tendsto (fun i => 1 / (M i : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp h.top
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos he),
    hz.eventually (gt_mem_nhds (half_pos he))] with i hi hi'
  have hb := cyclic_error (h.pos i) (h.col i) (h.sub i)
  rw [Real.dist_eq,abs_lt] at hi ⊢
  rw [abs_le] at hb
  constructor <;> linarith

theorem independent_limit (h : Scheme M L t a p) {U Q : Measure Ω}
    (hu : DPP a U) (hq : Retained 1 p Q) :
    Tendsto (fun i => cyclic (M i) (L i) (t i) / M i) atTop
      (𝓝 (rho (((U.prod Q).map intersectBits).map encode))) :=
  cyclic_limit h (independent_thinning hu hq) (stationary_retained hu hq 1)

end Mimics.Frequency
