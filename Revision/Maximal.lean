module
public import Mimics.ProjectionLift
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
namespace Mimics.Spatial
set_option maxHeartbeats 800000
variable {Q : Measure Counts} {f : Counts → ℝ}

theorem shift_meas (j : ℤ) : Measurable (shift j) :=
  Measurable.of_eval fun i => measurable_pi_apply (i+j)

def peak (f : Counts → ℝ) : ℕ → Counts → ℝ :=
  Nat.rec (motive := fun _ => Counts → ℝ) (fun _ => 0)
    (fun _ prev x => max 0 (f x + prev (shift 1 x)))

theorem peak_succ (f : Counts → ℝ) (n : ℕ) (x : Counts) :
    peak f (n+1) x = max 0 (f x + peak f n (shift 1 x)) := rfl

theorem peak_nn (n : ℕ) (x : Counts) : 0 ≤ peak f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem peak_mono (x : Counts) : Monotone (fun n => peak f n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact peak_nn 1 x
  | succ n ih =>
    simp only [peak_succ]
    exact max_le_max le_rfl (add_le_add le_rfl (ih _))

theorem peak_meas (hm : Measurable f) (n : ℕ) : Measurable (peak f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hm.add (ih.comp (shift_meas 1)))

def bounded (f : Counts → ℝ) : Set Counts := {x | ∃ b : ℝ, ∀ n, peak f n x ≤ b}

theorem bounded_meas (hm : Measurable f) : MeasurableSet (bounded f) := by
  have he : bounded f = ⋃ k : ℕ, ⋂ n : ℕ, {x | peak f n x ≤ (k:ℝ)} := by
    ext x
    simp only [bounded,mem_ofPred_eq,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨k,hk⟩ := exists_nat_gt b
      exact ⟨k,fun n => (hb n).trans hk.le⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,hk⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le (peak_meas hm n) measurable_const

theorem bounded_one (x : Counts) : shift 1 x ∈ bounded f ↔ x ∈ bounded f := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 0 (f x+b),?_⟩
    rintro (_|n)
    · exact le_max_left _ _
    · exact max_le_max le_rfl (add_le_add le_rfl (hb n))
  · rintro ⟨b,hb⟩
    refine ⟨b-f x,fun n => ?_⟩
    have := (le_max_right _ _).trans (hb (n+1))
    change f x + peak f n (shift 1 x) ≤ b at this
    linarith

theorem bounded_shift (j : ℤ) (x : Counts) : shift j x ∈ bounded f ↔ x ∈ bounded f := by
  have hn (k : ℕ) (y : Counts) : shift k y ∈ bounded f ↔ y ∈ bounded f := by
    induction k with
    | zero => rw [Nat.cast_zero,show shift 0 y = y by funext i;simp [shift]]
    | succ k ih =>
      rw [show shift (↑(k+1:ℕ)) y = shift 1 (shift k y) by
        funext i; unfold shift; congr 1; omega]
      exact (bounded_one _).trans ih
  rcases le_total 0 j with h | h
  · simpa [Int.toNat_of_nonneg h] using hn j.toNat x
  · have he : shift ((-j).toNat) (shift j x) = x := by
      funext i; unfold shift; congr 1; omega
    have hh := hn (-j).toNat (shift j x)
    rw [he] at hh
    exact hh.symm

variable [IsProbabilityMeasure Q]
theorem peak_int (hq : ShiftErgodic Q) (hi : Integrable f Q) (n : ℕ) :
    Integrable (peak f n) Q := by
  have ht : MeasurePreserving (shift 1) Q Q := ⟨shift_meas _,hq.1 _⟩
  induction n with
  | zero => exact integrable_const _
  | succ n ih =>
    exact (integrable_const (0:ℝ)).sup (hi.add (ht.integrable_comp_of_integrable ih))

def hit (f : Counts → ℝ) (n : ℕ) := {x | 0 < peak f (n+1) x}

theorem hit_meas (hm : Measurable f) (n : ℕ) : MeasurableSet (hit f n) :=
  measurableSet_lt measurable_const (peak_meas hm _)

theorem maximal (hq : ShiftErgodic Q) (hm : Measurable f) (hi : Integrable f Q) (n : ℕ) :
    0 ≤ ∫ x, (hit f n).indicator f x ∂Q := by
  have ht : MeasurePreserving (shift 1) Q Q := ⟨shift_meas _,hq.1 _⟩
  have hn := peak_int hq hi n
  have he : (∫ x, peak f n (shift 1 x) ∂Q) = ∫ x, peak f n x ∂Q := by
    rw [← integral_map (shift_meas 1).aemeasurable (peak_meas hm n).aestronglyMeasurable,hq.1]
  have hp : Integrable (fun x => peak f n (shift 1 x)) Q :=
    ht.integrable_comp_of_integrable hn
  have hb (x : Counts) : peak f n x - peak f n (shift 1 x) ≤ (hit f n).indicator f x := by
    have hl : peak f n x ≤ peak f (n+1) x := peak_mono x (Nat.le_succ n)
    by_cases hx : x ∈ hit f n
    · rw [indicator_of_mem hx]
      change 0 < peak f (n+1) x at hx
      rw [peak_succ] at hx hl
      have ha := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
      rw [max_eq_right ha.le] at hl;linarith
    · rw [indicator_of_notMem hx]
      change ¬0 < peak f (n+1) x at hx
      linarith [peak_nn (f:=f) n (shift 1 x)]
  have hr := integral_mono (hn.sub hp) (hi.indicator (hit_meas hm n)) hb
  simp only [Pi.sub_apply] at hr
  rw [integral_sub hn hp,he,sub_self] at hr
  exact hr

theorem bounded_ae (hq : ShiftErgodic Q) (hm : Measurable f) (hi : Integrable f Q)
    (hneg : (∫ x, f x ∂Q) < 0) : ∀ᵐ x ∂Q, x ∈ bounded f := by
  have hb := bounded_meas hm
  rcases hq.2 (bounded f) hb (fun j => Eventually.of_forall fun x =>
    bounded_shift (f:=f) j x) with hzero | hone
  · have hfail : ∀ᵐ x ∂Q, x ∉ bounded f := by simpa [ae_iff] using hzero
    have ht : Tendsto (fun n => ∫ x, (hit f n).indicator f x ∂Q) atTop (𝓝 (∫ x, f x ∂Q)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => (hi.indicator (hit_meas hm n)).aestronglyMeasurable) hi.norm
      · intro n
        filter_upwards with x
        by_cases hx : x ∈ hit f n <;> simp [hx]
      · filter_upwards [hfail] with x hx
        change ¬ ∃ b : ℝ, ∀ n, peak f n x ≤ b at hx
        push Not at hx
        obtain ⟨k,hk⟩ := hx 0
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with n hn
        exact (indicator_of_mem (show x ∈ hit f n from
          hk.trans_le (peak_mono x (by omega : k ≤ n+1))) _).symm
    exact (hneg.not_ge (ge_of_tendsto ht (Eventually.of_forall (maximal hq hm hi)))).elim
  · rw [ae_iff]
    exact (prob_compl_eq_one_sub hb).trans (by rw [hone,tsub_self])
end Mimics.Spatial
