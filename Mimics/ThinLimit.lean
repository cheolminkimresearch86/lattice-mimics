module

public import Mimics.ThinShift
public import Mimics.ArcStrict

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Thin
open Mimics.Cycle Binary MeasureTheory Filter Topology
variable {m l r : ℕ}
variable {M L t : ℕ → ℕ} {a p : ℝ}

def Retained (a p : ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ ∀ I, P.real (hit I) =
    p^I.card * Matrix.det (fun i j : I => Kernel a i.val j.val)

structure Scheme (M L t : ℕ → ℕ) (a p : ℝ) : Prop where
  a_pos : 0 < a
  p_pos : 0 < p
  pos : ∀ n, 0 < M n
  col : ∀ n, L n ≤ M n
  sub : ∀ n, t n ≤ L n
  top : Tendsto M atTop atTop
  lr : Tendsto (fun n => L n / (M n : ℝ)) atTop (𝓝 a)
  tr : Tendsto (fun n => t n / (L n : ℝ)) atTop (𝓝 p)

def seqLaw (h : Scheme M L t a p) (n : ℕ) : ProbabilityMeasure Ω :=
  ⟨law (h.pos n) (L n) (t n), law_prob (h.pos n) (h.col n) (h.sub n)⟩

theorem subseq_retained (h : Scheme M L t a p) {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure Ω} (hc : Tendsto (seqLaw h ∘ φ) atTop (𝓝 P)) :
    Retained a p (P : Measure Ω) := by
  refine ⟨inferInstance,fun I => ?_⟩
  have hu : Tendsto (fun n => (law (h.pos (φ n)) (L (φ n)) (t (φ n))).real (hit I))
      atTop (𝓝 ((P : Measure Ω).real (hit I))) :=
    (NNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hc (hit_clopen I))
  simp_rw [law_hit _ (h.col _) (h.sub _)] at hu
  exact tendsto_nhds_unique hu
    ((hit_limit h.a_pos h.p_pos h.pos h.col h.sub h.top h.lr h.tr I).comp ht)

theorem retained_unique {P Q : Measure Ω} (h : Retained a p P) (g : Retained a p Q) :
    P = Q := by
  let _ := h.1
  let _ := g.1
  exact hit_ext (fun I => (h.2 I).trans (g.2 I).symm)

theorem retained_exists (h : Scheme M L t a p) : ∃ P : Measure Ω, Retained a p P := by
  obtain ⟨P,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq
    (x := seqLaw h) (fun _ => Set.mem_univ _)
  exact ⟨P,subseq_retained h hφ.tendsto_atTop ht⟩

theorem weak_limit (h : Scheme M L t a p) {P : Measure Ω} (g : Retained a p P) :
    Tendsto (seqLaw h) atTop (𝓝 (⟨P,g.1⟩ : ProbabilityMeasure Ω)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨Q,_,φ,hφ,hq⟩ := isCompact_univ.tendsto_subseq
    (x := seqLaw h ∘ ns) (fun _ => Set.mem_univ _)
  have hD := subseq_retained h (hn.comp hφ.tendsto_atTop) hq
  have he : Q = (⟨P,g.1⟩ : ProbabilityMeasure Ω) := Subtype.ext (retained_unique hD g)
  exact ⟨φ,he ▸ hq⟩

theorem pattern_limit (h : Scheme M L t a p) {P : Measure Ω} (g : Retained a p P)
    {E : Set Ω} (he : IsClopen E) :
    Tendsto (fun n => (law (h.pos n) (L n) (t n)).real E) atTop (𝓝 (P.real E)) :=
  (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (weak_limit h g) he)

theorem unit_minor (I : Finset ℤ) :
    Matrix.det (fun i j : I => Kernel 1 i.val j.val) = 1 := by
  have he : (Matrix.of fun i j : I => Kernel 1 i.val j.val) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Kernel]
    · have hn : i.val ≠ j.val := fun e => h (Subtype.ext e)
      rw [Matrix.of_apply, Matrix.one_apply_ne h,Arc.offdiag zero_lt_one hn]
      rw [one_mul,mul_comm,← Int.cast_sub,Real.sin_int_mul_pi,zero_div]
  exact (congrArg Matrix.det he).trans Matrix.det_one

theorem iid_exists (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ P : Measure Ω, Retained 1 p P := by
  have ht (n : ℕ) : modes p n ≤ period n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (by positivity) hp1
  have hl : Tendsto (fun n => period n / (period n : ℝ)) atTop (𝓝 (1:ℝ)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n =>
      (div_self (Nat.cast_ne_zero.mpr (period_pos n).ne')).symm
  exact retained_exists (M := period) (L := period) (t := modes p)
    ⟨zero_lt_one,hp,period_pos,fun _ => le_rfl,ht,period_top,hl,modes_ratio hp.le⟩

end Mimics.Thin
