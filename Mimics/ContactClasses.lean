module

public import Mimics.Corollary83
public import Mimics.TheoremB

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Stability
set_option maxHeartbeats 800000

variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts}

def fixedSet (ha : 0 < a) (B : ℝ) := contact '' {Q | FixedClass ha B Q}

def independentSet (ha : 0 < a) (B : ℝ) :=
  contact '' {Q | IsProbabilityMeasure Q ∧
    ∃ ν, Phase ν ∧ Mimic B (physical ha (ν.prod Q))}

def stationarySet (ha : 0 < a) (B : ℝ) :=
  contact '' {Q | ∃ J, JointLaw J ∧ Q = J.map Prod.snd ∧
    Mimic B (physical ha J) ∧ Invariant (physical ha J)}

def fixedSup (ha : 0 < a) (B : ℝ) := sSup (fixedSet ha B)
def stationarySup (ha : 0 < a) (B : ℝ) := sSup (stationarySet ha B)

theorem independent_eq (ha : 0 < a) (hB : 0 < B) :
    independentSet ha B = fixedSet ha B := by
  apply congrArg (Set.image contact)
  ext Q
  constructor
  · rintro ⟨hq,ν,hν,hm⟩
    exact Endpoint.align_product hB hν hq hm
  · rintro ⟨hq,hm⟩
    have hν : Phase (Measure.dirac 0) := by
      exact ⟨inferInstance,by simp⟩
    refine ⟨hq,Measure.dirac 0,hν,?_⟩
    rw [Measure.dirac_prod,physical,Measure.map_map (grid_measurable ha)
      (show Measurable (Prod.mk (0 : ℝ) : Counts → Joint) from measurable_const.prodMk measurable_id)]
    exact hm

theorem stationary_sub (ha : 0 < a) (hB : 0 < B) :
    stationarySet ha B ⊆ fixedSet ha B := by
  apply Set.image_mono
  rintro _ ⟨J,hj,rfl,hm,hs⟩
  exact Endpoint.align_joint hB hj hm (Or.inl hs)

theorem contact_integrable (hq : FixedClass ha B Q) (g : Envelope B 1) :
    Integrable (fun N => ((N 0).descFactorial 2 : ℝ)) Q ∧ contact Q ≤ momentCap g 2 := by
  let _ := hq.1
  have hu := moment (ha:=ha) (Q:=Q) (by decide : 0 < (2:ℕ)) (hq.2.2 2 (by decide)) g 0
  let f (N : Counts) := ((N 0).descFactorial 2 : ℝ)
  have hf : Continuous f :=
    (continuous_of_discreteTopology (f:=fun n : ℕ => (n.descFactorial 2:ℝ))).comp (continuous_apply 0)
  have hle (N : Counts) : f N ≤ (N 0:ℝ)^2 := by
    unfold f
    exact_mod_cast Nat.descFactorial_le_pow (N 0) 2
  have hi : Integrable f Q := by
    refine hu.1.mono' hf.aestronglyMeasurable (ae_of_all _ fun N => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hle N
  exact ⟨hi,(integral_mono hi hu.1 hle).trans hu.2⟩

theorem fixed_bounded (ha : 0 < a) (hB : 0 < B) : BddAbove (fixedSet ha B) := by
  obtain ⟨_,g,_⟩ := envelope_exists hB 1
  refine ⟨momentCap g 2,?_⟩
  rintro _ ⟨Q,hq,rfl⟩
  exact (contact_integrable hq g).2

theorem stationary_le (ha : 0 < a) (hB : 0 < B) : stationarySup ha B ≤ fixedSup ha B := by
  have hu := fixed_bounded ha hB
  unfold stationarySup fixedSup
  rcases (stationarySet ha B).eq_empty_or_nonempty with hx|hx
  · rw [hx,Real.sSup_empty]
    rcases (fixedSet ha B).eq_empty_or_nonempty with hy|⟨y,hy⟩
    · rw [hy,Real.sSup_empty]
    · obtain ⟨Q,hq,rfl⟩ := hy
      exact (contact_nonneg Q).trans (le_csSup hu ⟨Q,hq,rfl⟩)
  exact csSup_le hx fun _ hy => le_csSup hu (stationary_sub ha hB hy)

theorem positive_contact (ha : 0 < a) (hu : a < 1) (hB : 0 < B) (hp : Sampled a P)
    (hb : a*B < threshold P) : 0 < stationarySup ha B ∧ 0 < fixedSup ha B := by
  obtain ⟨Q,hq,_,_,hc,_,hf,hs,_⟩ := (theorem_B a B ha hu hB P hp hb).2.2
  have hν := Alignment.uniform_phase
  let _ := hν.1
  have hj : JointLaw (uniform.prod Q) := ⟨inferInstance,Measure.quasiMeasurePreserving_fst.ae hν.2⟩
  have hm : contact Q ∈ stationarySet ha B :=
    ⟨Q,⟨uniform.prod Q,hj,by simp,hf uniform hν,hs.1⟩,rfl⟩
  have h := hc.trans_le (le_csSup ((fixed_bounded ha hB).mono (stationary_sub ha hB)) hm)
  exact ⟨h,h.trans_le (stationary_le ha hB)⟩

end Mimics.Stability
