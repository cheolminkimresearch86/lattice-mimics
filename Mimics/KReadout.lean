module

public import Mimics.KApprox
public import Mimics.KCharacteristic

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open scoped ContDiff
variable {ι : Type} [Fintype ι] (a b : ι → ℝ)

def readout (C : Config) (i : ι) := C.realCount (Set.Icc (a i) (b i))

omit [Fintype ι] in
theorem readout_meas : Measurable (readout a b) :=
  Measurable.of_eval fun _ => Config.measurable_realCount measurableSet_Icc

def margin := ‖a‖ + ‖b‖ + 2

theorem endpoints (i : ι) : -margin a b + 2 ≤ a i ∧ b i ≤ margin a b - 2 := by
  have ha := norm_le_pi_norm a i
  have hb := norm_le_pi_norm b i
  rw [Real.norm_eq_abs] at ha hb
  unfold margin
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp hb).2,norm_nonneg a,norm_nonneg b]

variable (L : StrongDual ℝ (ι → ℝ))
def sequenceProbe (n : ℕ) : Probe (-margin a b) (margin a b) where
  f x := L (fun i => boxCut (a i) (b i) n x)
  smooth := L.contDiff.comp (contDiff_pi.mpr fun _ => boxCut_smooth _ _ _)
  off x hx := by
    have he : (fun i => boxCut (a i) (b i) n x) = 0 :=
      funext fun i => boxCut_off (endpoints a b i).1 (endpoints a b i).2 hx n
    rw [he,map_zero]

theorem label_sum (C : Config) (i : ι) :
    (∑ l : ↥(labelsIn C (-margin a b) (margin a b)),
      (Set.Icc (a i) (b i)).indicator (fun _ => (1:ℝ)) l.val.1) = readout a b C i := by
  classical
  let f (l : C.Label) := (Set.Icc (a i) (b i)).indicator (fun _ => (1:ℝ)) l.1
  have hs : labelsIn C (a i) (b i) ⊆ labelsIn C (-margin a b) (margin a b) := by
    intro l hl
    have hx := (labelsIn_mem _ _ _ _).mp hl
    apply (labelsIn_mem _ _ _ _).mpr
    constructor <;> linarith [hx.1,hx.2,(endpoints a b i).1,(endpoints a b i).2]
  rw [←sum_subtype _ (fun _ => Iff.rfl) f,←sum_subset hs (fun l _ hl =>
    Set.indicator_of_notMem ((labelsIn_mem _ _ _ _).not.mp hl) _),readout,realCount_localN]
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun l hl =>
    Set.indicator_of_mem ((labelsIn_mem _ _ _ _).mp hl) (fun _ => (1:ℝ)))]
  simp [localN]

theorem readout_eventually (C : Config) : ∀ᶠ n in atTop, obs (sequenceProbe a b L n) C =
    L (readout a b C) := by
  let J := ↥(labelsIn C (-margin a b) (margin a b))
  have hh : ∀ᶠ n in atTop, ∀ l : J, ∀ i, boxCut (a i) (b i) n l.val.1 =
      (Set.Icc (a i) (b i)).indicator (fun _ => (1:ℝ)) l.val.1 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => boxCut_at _ _ _
  filter_upwards [hh] with n hn
  change (∑ l : J, L (fun i => boxCut (a i) (b i) n l.val.1)) = _
  rw [←map_sum]
  congr 1
  funext i
  simp only [Finset.sum_apply]
  exact (sum_congr rfl (fun l _ => hn l i)).trans (label_sum a b C i)

end Mimics.HalfTest
