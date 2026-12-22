module

public import Mimics.Grid

@[expose] public section
/-! Arbitrary-spacing version of the fiberwise proof in Cheolmin Kim,
Work 2 W17 Work2/FactorialFibers.lean. We use its pattern equivalence and
cardinality lemma without any changes, and replace the half-cell map. -/
noncomputable section
open Set Work2.Model Work2.Model.Config
namespace Mimics
variable {a : ℝ} (ha : 0 < a) (θ : ℝ) (N : Counts)

def sendLabel (l : GridLabels N) : (grid ha θ N).Label :=
  ⟨site a θ l.1, Fin.cast (grid_at ha θ N l.1).symm l.2⟩

theorem sendLabel_bijective : Function.Bijective (sendLabel ha θ N) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hx := congrArg Sigma.fst he
    have hij : i = j := site_inj ha θ hx
    subst j
    have hv := congrArg (fun l : (grid ha θ N).Label => l.2.val) he
    exact congrArg (Sigma.mk i) (Fin.ext hv)
  · rintro ⟨x,u⟩
    have hpos : (grid ha θ N).mult x ≠ 0 := by intro hn; have := u.isLt; omega
    have hr : x ∈ range (site a θ) := by
      by_contra h
      exact hpos (grid_off ha θ N h)
    obtain ⟨j,rfl⟩ := hr
    exact ⟨⟨j, Fin.cast (grid_at ha θ N j) u⟩, by simp [sendLabel]⟩

def labelEquiv : GridLabels N ≃ (grid ha θ N).Label :=
  Equiv.ofBijective _ (sendLabel_bijective ha θ N)

def multiplicity {n : ℕ} (s : Fin n → ℤ) : ℕ :=
  ∏ j : range s, (N j.val).descFactorial (Nat.card {i : Fin n // s i = j.val})

/-- The entire spatial tuple may repeat. Its occurrence labels must be distinct. -/
theorem factorial_grouped {n : ℕ} (F : Coordinates n → ℂ)
    (hF : Summable (fun l : Fin n ↪ (grid ha θ N).Label => F (fun i => (l i).1))) :
    HasSum (fun s : Fin n → ℤ => multiplicity N s • F (fun i => site a θ (s i)))
      ((grid ha θ N).factorialSum F) := by
  classical
  let e := (Equiv.refl (Fin n)).embeddingCongr (labelEquiv ha θ N)
  let g (l : Fin n ↪ GridLabels N) := F (fun i => site a θ (l i).1)
  have hsum : HasSum g ((grid ha θ N).factorialSum F) := e.hasSum_iff.mpr hF.hasSum
  convert (hsum.tsum_fiberwise (SitePattern N)) using 1
  apply funext
  intro s
  symm
  let E := {l : Fin n ↪ GridLabels N // SitePattern N l = s}
  let : Finite E := Finite.of_equiv _ (patternEquiv N s).symm
  let : Fintype E := Fintype.ofFinite E
  change ∑' l : E, g l.val = _
  have hv (l : E) : g l.val = F (fun i => site a θ (s i)) := by
    change F (fun i => site a θ (SitePattern N l.val i)) = _
    rw [show SitePattern N l.val = s from l.property]
  simp only [tsum_fintype, hv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card]
  exact congrArg (fun m : ℕ => m • F (fun i => site a θ (s i))) (pattern_card N s)

end Mimics
