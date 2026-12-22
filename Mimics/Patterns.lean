module

public import Mimics.PatternMass
public import Mimics.ArcStrict

@[expose] public section
/-! Exact probabilities of patterns on finitely many labelled sites.
The induction removes one vacancy at a time, including the no-hole case. -/
noncomputable section
open MeasureTheory Set
namespace Mimics.Binary
open FiniteLaw

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℝ} {P : Measure Ω}

def pattern (s : ι → ℤ) (S E : Finset ι) : Set Ω :=
  {x | (∀ i ∈ S, x (s i) = true) ∧ ∀ j ∈ E, x (s j) ≠ true}

omit [Fintype ι] [DecidableEq ι] in
theorem pattern_meas (s : ι → ℤ) (S E : Finset ι) : MeasurableSet (pattern s S E) := by
  have hm (i : ι) : MeasurableSet {x : Ω | x (s i) = true} :=
    measurable_pi_apply (s i) (measurableSet_singleton _)
  have he : pattern s S E = (⋂ i : S, {x : Ω | x (s i) = true}) ∩
      (⋂ i : E, {x : Ω | x (s i) = true}ᶜ) := by ext x; simp [pattern]
  rw [he]
  exact (MeasurableSet.iInter fun _ => hm _).inter (MeasurableSet.iInter fun _ => (hm _).compl)

theorem pattern_det (h : DPP a P) (s : ι → ℤ) (hs : Function.Injective s)
    (S E : Finset ι) (hd : Disjoint E S) :
    P.real (pattern s S E) = (rows (Arc.block a s) (S ∪ E)ᶜ S).det := by
  let _ := h.1
  induction E using Finset.induction_on generalizing S with
  | empty =>
    have he : pattern s S ∅ = test (fun i : S => s i) := by ext x; simp [pattern, test]
    rw [he, Finset.union_empty, fixed_rows]
    exact labelled h _ (hs.comp Subtype.val_injective)
  | @insert i E hi ih =>
    obtain ⟨hn,hd⟩ := Finset.disjoint_insert_left.mp hd
    have hsub : pattern s (insert i S) E ⊆ pattern s S E := by
      rintro x ⟨hx,hx'⟩
      exact ⟨fun j hj => hx j (Finset.mem_insert_of_mem hj), hx'⟩
    have he : pattern s S (insert i E) = pattern s S E \ pattern s (insert i S) E := by
      ext x
      simp only [pattern, mem_sdiff, mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    let F := (S ∪ insert i E)ᶜ
    have hf : i ∉ F := by simp [F]
    have hu : (S ∪ E)ᶜ = insert i F := by
      ext j
      by_cases hj : j = i <;> simp [F, hj, hi, hn]
    have hv : (insert i S ∪ E)ᶜ = F := by
      ext j
      simp only [F, Finset.mem_compl, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [he, measureReal_sdiff hsub (pattern_meas _ _ _), ih S hd,
      ih _ (Finset.disjoint_insert_right.mpr ⟨hi,hd⟩), hu, hv]
    exact sub_eq_iff_eq_add.mpr (split_row _ F S i hf hn).symm

theorem exact_pattern (h : DPP a P) (s : ι → ℤ) (hs : Function.Injective s) (S : Finset ι) :
    P.real (pattern s S Sᶜ) = atom (Arc.block a s) S := by
  simpa [atom] using pattern_det h s hs S Sᶜ disjoint_compl_left

theorem pattern_formula (ha : a ∈ Ioo (0 : ℝ) 1) (h : DPP a P) (s : ι → ℤ)
    (hs : Function.Injective s) (S : Finset ι) :
    let K := Arc.block a s
    P.real (pattern s S Sᶜ) = (1-K).det * minor (K * (1-K)⁻¹) S := by
  rw [exact_pattern h s hs]
  exact atom_factor (Arc.upper ha s hs) S

theorem full_support (ha : a ∈ Ioo (0 : ℝ) 1) (h : DPP a P) (s : ι → ℤ)
    (hs : Function.Injective s) (S : Finset ι) : 0 < P.real (pattern s S Sᶜ) := by
  rw [exact_pattern h s hs]
  exact atom_pos (Arc.lower ha.1 s hs) (Arc.upper ha s hs) S

theorem counts_full_support {Q : Measure Counts} (ha : a ∈ Ioo (0 : ℝ) 1) (h : Sampled a Q)
    (s : ι → ℤ) (hs : Function.Injective s) (S : Finset ι) :
    0 < Q.real {N | ∀ i, N (s i) = if i ∈ S then 1 else 0} := by
  have hm : MeasurableSet {N : Counts | ∀ i, N (s i) = if i ∈ S then 1 else 0} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply (s i) (measurableSet_singleton _)
  have he : encode ⁻¹' {N : Counts | ∀ i, N (s i) = if i ∈ S then 1 else 0} =
      pattern s S Sᶜ := by
    ext x
    simp only [mem_preimage, pattern, mem_ofPred_eq, encode, Finset.mem_compl]
    constructor
    · intro hx
      exact ⟨fun i hi => by simpa [hi] using hx i, fun i hi => by simpa [hi] using hx i⟩
    · rintro ⟨h1,h2⟩ i
      by_cases hi : i ∈ S
      · simp [hi,h1 i hi]
      · simp [hi,h2 i hi]
  have hz := full_support ha (decodes h) s hs S
  rw [← he, ← map_measureReal_apply encode_meas hm, roundtrip h] at hz
  exact hz

end Mimics.Binary
