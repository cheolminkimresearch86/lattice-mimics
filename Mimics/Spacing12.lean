module
public import Mimics.Examples12
public import Mimics.BinaryExt
public import Mimics.RateOrder

@[expose] public section
noncomputable section
open MeasureTheory
namespace Mimics.Cert

theorem spacing_bounds {a : ℝ} {P : Measure Counts}
    (ha : a ∈ Set.Ioo (0:ℝ) (1/(1+1))) (hp : Sampled a P) (hc : 2 * 1 * a + rho P = 1) :
    a ∈ Set.Ioo ((3999384135154356:ℝ)/10000000000000000) (3999384135154357/10000000000000000) := by
  constructor
  · by_contra! h
    obtain ⟨Q,hq⟩ := (reference (3999384135154356/10000000000000000) (by constructor <;> norm_num)).exists
    have ho := (Parity.rate_order _ _ ha.1 h (by norm_num) P Q hp hq).1
    linarith only [hc,ho,h,(f_left hq).2]
  · by_contra! h
    obtain ⟨Q,hq⟩ := (reference (3999384135154357/10000000000000000) (by constructor <;> norm_num)).exists
    have ho := (Parity.rate_order _ _ (by norm_num) h (by linarith only [ha.2]) Q P hq hp).1
    linarith only [hc,ho,h,(f_right hq).1]

theorem spacing_one :
    ∃! a : ℝ, a ∈ Set.Ioo ((3999384135154356:ℝ)/10000000000000000) (3999384135154357/10000000000000000) ∧
      ∃ P, Sampled a P ∧ 2 * 1 * a + rho P = 1 := by
  obtain ⟨a,⟨ha,P,hp,hc⟩,hu⟩ := Parity.unique_crossing 1 (by norm_num)
  refine ⟨a,⟨spacing_bounds ha hp hc,P,hp,hc⟩,?_⟩
  rintro b ⟨hb,H⟩
  exact hu b ⟨by constructor <;> linarith only [hb.1,hb.2],H⟩

end Mimics.Cert
