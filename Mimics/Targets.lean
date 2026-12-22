module

public import Mimics.Grid
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
/-! Paper I v1.0.0, pp. 2–3. Candidate specifications. Every named goal
is a definition, never a postulate. No proof module for A, B or C is used.
Laws are represented on the canonical configuration or phase/count space. -/
noncomputable section
open Set MeasureTheory Work2.Model
open scoped ENNReal
namespace Mimics

def Box {r : ℕ} (B : ℝ) (F : SchwartzMap (Coordinates r) ℂ) : Prop :=
  IsCompact (tsupport (fourier F)) ∧ ∀ ξ ∈ tsupport (fourier F), ∀ i, |ξ i| < B

/-- Ordinary sums and expectations. In particular Lean's default value
of a divergent series or a nonintegrable integral cannot certify a match. -/
def AtOrder (B : ℝ) (X : Measure Config) (r : ℕ) : Prop :=
  ∀ F : SchwartzMap (Coordinates r) ℂ, Box B F →
    (∀ᵐ C ∂X, Summable (fun l : Fin r ↪ C.Label => F (fun i => (l i).1))) ∧
    Integrable (fun C => C.factorialSum F) X ∧
    (∫ C, C.factorialSum F ∂X) = ∫ x : Coordinates r, F x * (sineDensity x : ℂ)

def Mimic (B : ℝ) (X : Measure Config) : Prop :=
  IsProbabilityMeasure X ∧ ∀ r, 1 ≤ r → AtOrder B X r

abbrev Joint := ℝ × Counts
def Phase (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ᵐ θ ∂ν, θ ∈ Ico (0:ℝ) 1
def JointLaw (J : Measure Joint) : Prop :=
  IsProbabilityMeasure J ∧ ∀ᵐ p ∂J, p.1 ∈ Ico (0:ℝ) 1
def uniform : Measure ℝ := volume.restrict (Ico 0 1)
def physical {a : ℝ} (ha : 0 < a) (J : Measure Joint) : Measure Config :=
  J.map (fun p => grid ha p.1 p.2)
def fixed {a : ℝ} (ha : 0 < a) (θ : ℝ) (Q : Measure Counts) : Measure Config :=
  Q.map (grid ha θ)
def Invariant (X : Measure Config) : Prop := Stationary X id
def IntensityOne (X : Measure Config) : Prop := X.bind Config.countingMeasure = volume
def Kernel (a : ℝ) (i j : ℤ) : ℝ := a * Work2.sineKernel (a * ((i : ℝ) - j))
def Sampled (a : ℝ) (P : Measure Counts) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ N ∂P, ∀ j, N j ≤ 1) ∧
  ∀ I : Finset ℤ, P.real {N | ∀ j ∈ I, N j = 1} =
    Matrix.det (fun i j : I => Kernel a i.val j.val)

def rho (P : Measure Counts) : ℝ :=
  ∑' d : ℕ, if Odd d then
    P.real {N | N 0 = 1 ∧ N (d : ℤ) = 1 ∧ ∀ j : ℤ, 0 < j → j < d → N j = 0} else 0

def threshold (P : Measure Counts) : ℝ := (1 - rho P) / 2
def contact (P : Measure Counts) : ℝ :=
  ∫ N, ((N 0).descFactorial 2 : ℝ) ∂P

def shift (k : ℤ) (N : Counts) : Counts := fun j => N (j+k)
def ShiftErgodic (Q : Measure Counts) : Prop :=
  (∀ k, Q.map (shift k) = Q) ∧
  ∀ E : Set Counts, MeasurableSet E → (∀ k, shift k ⁻¹' E =ᵐ[Q] E) → Q E = 0 ∨ Q E = 1

def FlowErgodic (X : Measure Config) : Prop :=
  Invariant X ∧ ∀ E : Set Config, MeasurableSet E →
    (∀ t : ℝ, (fun C : Config => C.translate t) ⁻¹' E =ᵐ[X] E) → X E = 0 ∨ X E = 1

def OrderedRate (a : ℝ) (J : Measure Joint) (c : ℝ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    (∫⁻ p, ∑' j : ℤ, s.indicator (fun _ => ((p.2 j).descFactorial 2 : ℝ≥0∞))
      (site a p.1 j) ∂J) = ENNReal.ofReal c * volume s

def PrescribedHole (X : Measure Config) (u v : ℝ) : Prop :=
  ∀ᵐ C ∂X, C.count (Ioo u v) = 0

def ReferenceGoal : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → ∃! P, Sampled a P

def TheoremA : Prop :=
  ∀ B : ℝ, 0 < B →
    (∀ X, Mimic B X → ∀ u v, u < v → PrescribedHole X u v → v-u ≤ 1/(1+B)) ∧
    (∃ X, Mimic B X ∧ PrescribedHole X 0 (1/(1+B))) ∧
    (∀ a : ℝ, ∀ ha : 0 < a,
      ((∃ J, JointLaw J ∧ Mimic B (physical ha J)) ↔ a*(1+B) ≤ 1) ∧
      (a*(1+B) ≤ 1 → ∀ θ ∈ Ico (0:ℝ) 1, ∃ Q, IsProbabilityMeasure Q ∧ Mimic B (fixed ha θ Q)))

def TheoremB : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, a < 1 → 0 < B →
  ∀ P, Sampled a P → a*B < threshold P →
    a*(1+B) < 1 ∧ (∀ θ ∈ Ico (0:ℝ) 1, Mimic B (fixed ha θ P)) ∧
    ∃ Q, IsProbabilityMeasure Q ∧ ShiftErgodic Q ∧ (∀ᵐ N ∂Q, ∀ j, N j ≤ 2) ∧
      0 < contact Q ∧ (∀ θ ∈ Ico (0:ℝ) 1, Mimic B (fixed ha θ Q)) ∧
      (∀ ν, Phase ν → Mimic B (physical ha (ν.prod Q))) ∧
      FlowErgodic (physical ha (uniform.prod Q)) ∧ IntensityOne (physical ha (uniform.prod Q)) ∧
      OrderedRate a (uniform.prod Q) (contact Q / a)

def TheoremC : Prop :=
  ∀ a B : ℝ, ∀ ha : 0 < a, 0 < B → a*(1+B) ≤ 1 →
  ∀ P, Sampled a P → threshold P ≤ a*B →
    (∀ θ ∈ Ico (0:ℝ) 1, ∀ Q, IsProbabilityMeasure Q → Mimic B (fixed ha θ Q) → Q = P) ∧
    (∀ J, JointLaw J → Mimic B (physical ha J) → Invariant (physical ha J) → J = uniform.prod P) ∧
    (∀ ν, Phase ν → ∀ Q, IsProbabilityMeasure Q → Mimic B (physical ha (ν.prod Q)) → Q = P) ∧
    (∀ ν, Phase ν → Mimic B (physical ha (ν.prod P)) ∧
      (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform))

/-- Package the existence of the reference with the two uses of its value. -/
def ClassificationGoal : Prop := ReferenceGoal ∧ TheoremA ∧ TheoremB ∧ TheoremC

end Mimics
