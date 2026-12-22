module

public import Mimics.KExponential

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

variable {n : ℕ} {L : Type}

@[instance_reducible] def parts (n : ℕ) : Fintype (Setoid (Fin n)) := by
  have h : Finite (Setoid (Fin n)) := Finite.of_injective (fun p : Setoid (Fin n) => p.r) (by
    intro a b he
    exact Setoid.ext (fun x y => iff_of_eq (congrFun (congrFun he x) y)))
  exact Fintype.ofFinite _

def slots (p : Setoid (Fin n)) := Nat.card (Quotient p)

def code (p : Setoid (Fin n)) (i : Fin n) : Fin (slots p) :=
  Finite.equivFin (Quotient p) (Quotient.mk p i)

theorem code_onto (p : Setoid (Fin n)) : Function.Surjective (code p) :=
  (Finite.equivFin (Quotient p)).surjective.comp Quotient.mk_surjective

theorem slots_pos (hn : 0 < n) (p : Setoid (Fin n)) : 0 < slots p :=
  Fin.pos (code p ⟨0,hn⟩)

theorem code_eq (p : Setoid (Fin n)) (i j : Fin n) : code p i = code p j ↔ p.r i j :=
  (Finite.equivFin (Quotient p)).injective.eq_iff.trans Quotient.eq

def restore (z : Σ p : Setoid (Fin n), Fin (slots p) ↪ L) (i : Fin n) := z.2 (code z.1 i)

theorem restore_ker (z : Σ p : Setoid (Fin n), Fin (slots p) ↪ L) :
    Setoid.ker (restore z) = z.1 := by
  apply Setoid.ext
  intro i j
  exact z.2.injective.eq_iff.trans (code_eq _ _ _)

theorem restore_injective : Function.Injective (restore (n:=n) (L:=L)) := by
  rintro ⟨p,u⟩ ⟨q,v⟩ he
  have hp : p = q := (restore_ker ⟨p,u⟩).symm.trans
    ((congrArg Setoid.ker he).trans (restore_ker ⟨q,v⟩))
  subst q
  have hu : u = v := by
    apply Function.Embedding.ext
    intro i
    obtain ⟨j,rfl⟩ := code_onto p i
    exact congrFun he j
  rw [hu]

theorem restore_onto : Function.Surjective (restore (n:=n) (L:=L)) := by
  intro v
  let p := Setoid.ker v
  choose s hs using code_onto p
  have he (i) : v (s (code p i)) = v i := (code_eq p _ _).mp (hs _)
  have hi : Function.Injective (fun j => v (s j)) := by
    intro i j hij
    have h := (code_eq p (s i) (s j)).mpr hij
    rwa [hs,hs] at h
  exact ⟨⟨p,⟨_,hi⟩⟩,funext he⟩

theorem expand [Fintype L] (w : L → ℝ) (n : ℕ) :
    (∑ j, w j)^n = ∑ p ∈ (parts n).elems,
      ∑ l : Fin (slots p) ↪ L, ∏ i, w (l (code p i)) := by
  classical
  let _ := parts n
  let e := Equiv.ofBijective (restore (n:=n) (L:=L)) ⟨restore_injective,restore_onto⟩
  rw [Fintype.sum_pow,←e.sum_comp (fun v => ∏ i, w (v i)),Fintype.sum_sigma]
  rfl

end Mimics.HalfTest
