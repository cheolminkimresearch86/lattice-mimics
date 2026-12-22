module
public import Mimics.WitnessLeft
public import Mimics.WitnessRight
public import Mimics.WitnessThird
public import Mimics.WitnessTwoFifths

@[expose] public section
noncomputable section
open MeasureTheory
namespace Mimics.Cert

theorem f_left {P : Measure Counts} (hp : Sampled ((3999384135154356:ℝ)/10000000000000000) P) :
    10^24 * (2 * (3999384135154356/10000000000000000) + rho P - 1) ∈
      Set.Icc (-91032063:ℝ) (-91032062) := by
  obtain ⟨hl,hu⟩ := boundLeft hp
  unfold threshold at hl hu
  constructor <;> linarith only [hl,hu]

theorem f_right {P : Measure Counts} (hp : Sampled ((3999384135154357:ℝ)/10000000000000000) P) :
    10^24 * (2 * (3999384135154357/10000000000000000) + rho P - 1) ∈
      Set.Icc (159524343:ℝ) 159524344 := by
  obtain ⟨hl,hu⟩ := boundRight hp
  unfold threshold at hl hu
  constructor <;> linarith only [hl,hu]

theorem f_two_fifths {P : Measure Counts} (hp : Sampled ((2:ℝ)/5) P) :
    10^24 * (2 * (2/5) + rho P - 1) ∈
      Set.Icc (154309258677927872108:ℝ) 154309258677927872109 := by
  obtain ⟨hl,hu⟩ := boundTwoFifths hp
  unfold threshold at hl hu
  constructor <;> linarith only [hl,hu]

theorem bandwidth_enclosed {P : Measure Counts} (hp : Sampled ((1:ℝ)/3) P) :
    10^24 * (threshold P / (1/3)) ∈
      Set.Icc (1249978303384794581012188:ℝ) 1249978303384794581012189 := by
  obtain ⟨hl,hu⟩ := boundThird hp
  constructor <;> linarith only [hl,hu]

theorem bandwidth {P : Measure Counts} (hp : Sampled ((1:ℝ)/3) P) :
    threshold P / (1/3) ∈ Set.Ioo ((12499783033847945:ℝ)/10^16) (12499783033847946/10^16) := by
  have h := bandwidth_enclosed hp
  constructor <;> linarith only [h.1,h.2]

theorem intro_bandwidth {P : Measure Counts} (hp : Sampled ((1:ℝ)/3) P) :
    threshold P / (1/3) ∈ Set.Ioo ((124997830:ℝ)/10^8) (124997831/10^8) := by
  have h := bandwidth hp
  constructor <;> linarith only [h.1,h.2]

theorem opposite {P : Measure Counts} (hp : Sampled ((1:ℝ)/3) P) :
    (1:ℝ)/3 * 1 < threshold P ∧ threshold P < 1/3 * (5/4) := by
  have h := intro_bandwidth hp
  constructor <;> linarith only [h.1,h.2]

end Mimics.Cert
