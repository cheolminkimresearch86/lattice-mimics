module

public import Work2.Cells
public import Work2.Occurrences
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Count the occurrence injections over each spatial tuple exactly. At a repeated
site the entries form an embedding *within that site*. This yields one descending
factorial per distinct visited site, for every order n. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Work2.Model.Config

abbrev GridLabels (N : ℤ → ℕ) := (j : ℤ) × Fin (N j)

def toLabel (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ)) (hs : C.OnHalfLattice θ)
    (l : GridLabels C.occupation) : C.Label :=
  ⟨θ+(l.1:ℝ)/2, Fin.cast (occupation_eq_mult C hθ hs l.1) l.2⟩

theorem toLabel_bijective (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ))
    (hs : C.OnHalfLattice θ) : Function.Bijective (toLabel C hθ hs) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hx := congrArg Sigma.fst he
    change θ+(i:ℝ)/2 = θ+(j:ℝ)/2 at hx
    have hre : (i:ℝ) = j := by linarith
    have hij : i=j := by exact_mod_cast hre
    subst j
    have hv := congrArg (fun l : C.Label => l.2.val) he
    exact congrArg (Sigma.mk i) (Fin.ext hv)
  · rintro ⟨x,u⟩
    have hpos : C.mult x ≠ 0 := by intro hn; have := u.isLt; omega
    obtain ⟨j,rfl⟩ := hs x hpos
    exact ⟨⟨j, Fin.cast (occupation_eq_mult C hθ hs j).symm u⟩, by simp [toLabel]⟩

def gridEquiv (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ)) (hs : C.OnHalfLattice θ) :
    GridLabels C.occupation ≃ C.Label :=
  Equiv.ofBijective _ (toLabel_bijective C hθ hs)

abbrev SitePattern {n : ℕ} (N : ℤ → ℕ) (l : Fin n ↪ GridLabels N) : Fin n → ℤ :=
  fun i => (l i).1

abbrev Slots {n : ℕ} (N : ℤ → ℕ) (s : Fin n → ℤ) :=
  (j : range s) → {i : Fin n // s i = j.val} ↪ Fin (N j.val)

def tupleOfSlots {n : ℕ} (N : ℤ → ℕ) (s : Fin n → ℤ) (u : Slots N s) :
    Fin n ↪ GridLabels N where
  toFun i := ⟨s i, u ⟨s i, ⟨i,rfl⟩⟩ ⟨i,rfl⟩⟩
  inj' := by
    intro i k he
    have hsite : s i = s k := congrArg Sigma.fst he
    let j : range s := ⟨s k, ⟨k,rfl⟩⟩
    have hj (z : Fin n) (hz : s z = j.val) :
        (⟨s z, u ⟨s z, ⟨z,rfl⟩⟩ ⟨z,rfl⟩⟩ : GridLabels N) =
          ⟨j.val, u j ⟨z,hz⟩⟩ := by
      obtain ⟨v,hv⟩ := j
      dsimp only at hz
      subst v
      rfl
    have e1 := (hj i hsite).symm.trans (he.trans (hj k rfl))
    have eq : (u j ⟨i,hsite⟩).val = (u j ⟨k,rfl⟩).val :=
      congrArg (fun t : GridLabels N => t.2.val) e1
    exact congrArg Subtype.val ((u j).injective (Fin.ext eq))

def slotsOfTuple {n : ℕ} (N : ℤ → ℕ) (s : Fin n → ℤ)
    (l : {l : Fin n ↪ GridLabels N // SitePattern N l = s}) : Slots N s :=
  fun j => {
    toFun := fun i => Fin.cast (congrArg N ((congrFun l.property i.val).trans i.property)) (l.val i.val).2
    inj' := by
      intro i k he
      apply Subtype.ext
      apply l.val.injective
      have hi := (congrFun l.property i.val).trans i.property
      have hk := (congrFun l.property k.val).trans k.property
      apply Sigma.ext (hi.trans hk.symm)
      apply (Fin.heq_ext_iff (congrArg N (hi.trans hk.symm))).mpr
      exact congrArg Fin.val he
  }

def patternEquiv {n : ℕ} (N : ℤ → ℕ) (s : Fin n → ℤ) :
    {l : Fin n ↪ GridLabels N // SitePattern N l = s} ≃ Slots N s where
  toFun := slotsOfTuple N s
  invFun := fun u => ⟨tupleOfSlots N s u, rfl⟩
  left_inv := by
    intro l
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    apply Sigma.ext (congrFun l.property i).symm
    apply (Fin.heq_ext_iff (congrArg N (congrFun l.property i).symm)).mpr
    rfl
  right_inv := by
    intro u
    funext j
    ext i
    obtain ⟨k,hk⟩ := j
    obtain ⟨i,hi⟩ := i
    dsimp only at hi
    subst k
    rfl

theorem pattern_card {n : ℕ} (N : ℤ → ℕ) (s : Fin n → ℤ) :
    Nat.card {l : Fin n ↪ GridLabels N // SitePattern N l = s} =
      ∏ j : range s, (N j.val).descFactorial (Nat.card {i : Fin n // s i = j.val}) := by
  classical
  rw [Nat.card_congr (patternEquiv N s)]
  simp [Slots, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_embedding_eq]

/-- Group an absolutely summable labelled test by its lattice pattern. -/
theorem hasSum_factorialSum_lattice {n : ℕ} (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ))
    (hs : C.OnHalfLattice θ) (F : Coordinates n → ℂ)
    (hF : Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1))) :
    HasSum (fun s : Fin n → ℤ =>
      (∏ j : range s, (C.occupation j.val).descFactorial (Nat.card {i : Fin n // s i = j.val}) : ℕ) •
        F (fun i => θ+(s i:ℝ)/2)) (C.factorialSum F) := by
  classical
  let e := (Equiv.refl (Fin n)).embeddingCongr (gridEquiv C hθ hs)
  let g (l : Fin n ↪ GridLabels C.occupation) := F (fun i => θ+((l i).1:ℝ)/2)
  have hsum : HasSum g (C.factorialSum F) := e.hasSum_iff.mpr hF.hasSum
  convert (hsum.tsum_fiberwise (SitePattern C.occupation)) using 1
  apply funext
  intro s
  symm
  let E := {l : Fin n ↪ GridLabels C.occupation // SitePattern C.occupation l = s}
  letI : Finite E := Finite.of_equiv _ (patternEquiv C.occupation s).symm
  letI : Fintype E := Fintype.ofFinite E
  change ∑' l : E, g l.val = _
  have hv (l : E) : g l.val = F (fun i => θ+(s i:ℝ)/2) := by
    have eq : SitePattern C.occupation l.val = s := l.property
    unfold g
    change F (fun i => θ+((SitePattern C.occupation l.val) i:ℝ)/2) = _
    rw [eq]
  simp only [tsum_fintype, hv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card]
  exact congrArg (fun m : ℕ => m • F (fun i => θ+(s i:ℝ)/2)) (pattern_card C.occupation s)

theorem factorialSum_lattice {n : ℕ} (C : Config) {θ : ℝ} (hθ : θ ∈ Ico 0 (1/2:ℝ))
    (hs : C.OnHalfLattice θ) (F : Coordinates n → ℂ)
    (hF : Summable (fun l : Fin n ↪ C.Label => F (fun i => (l i).1))) :
    C.factorialSum F = ∑' s : Fin n → ℤ,
      (∏ j : range s, (C.occupation j.val).descFactorial (Nat.card {i : Fin n // s i = j.val}) : ℕ) •
        F (fun i => θ+(s i:ℝ)/2) := by
  exact (hasSum_factorialSum_lattice C hθ hs F hF).tsum_eq.symm

#print axioms hasSum_factorialSum_lattice
#print axioms toLabel_bijective
#print axioms patternEquiv
#print axioms pattern_card
#print axioms factorialSum_lattice
end Work2.Model.Config
