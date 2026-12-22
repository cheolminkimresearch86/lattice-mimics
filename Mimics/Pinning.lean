module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mimics.Border
public import Mimics.Exposure

@[expose] public section
noncomputable section
open Finset
namespace Mimics.Cover
variable {ι : Type} [DecidableEq ι]

open Matrix FiniteLaw
open scoped Matrix ComplexConjugate

def incl (s : Family ι) (I : Finset ι) := s.filter (I ⊆ ·)

def DetRep (w : Weight ι) (s : Family ι) (K : Matrix ι ι ℂ) : Prop :=
  ∀ I : Finset ι, (∀ j ∈ I, Varies w s j) →
    (mass w (incl s I) : ℂ) = (mass w s : ℂ) * minor K I

def Admissible (w : Weight ι) (s : Family ι) : Prop :=
  ∃ K : Matrix ι ι ℂ, K.IsHermitian ∧ DetRep w s K

variable {K : Matrix ι ι ℂ} {s : Family ι} {w : Weight ι} {i j : ι}

theorem incl_at (s : Family ι) (i : ι) : incl s {i} = yes s i := by
  ext; simp [incl,yes]

theorem incl_yes (s : Family ι) (i : ι) (I : Finset ι) :
    incl (yes s i) I = incl s (insert i I) := by
  ext; simp [incl,yes,insert_subset_iff,and_assoc]

theorem split_incl (w : Weight ι) (s : Family ι) (i : ι) (I : Finset ι) :
    mass w (incl s I) = mass w (incl (yes s i) I) + mass w (incl (no s i) I) := by
  rw [split_mass w (incl s I) i]
  simp only [yes,no,incl,filter_filter]
  simp [and_comm]

theorem minor_at (K : Matrix ι ι ℂ) (i : ι) :
    minor K {i} = K i i := by
  let _ : Unique ↥({i} : Finset ι) :=
    ⟨⟨⟨i,mem_singleton_self _⟩⟩,fun x => Subtype.ext (mem_singleton.mp x.property)⟩
  rw [minor,det_unique]
  rfl

theorem occ_weight (hd : DetRep w s K) (hv : Varies w s i) :
    (mass w (yes s i) : ℂ) = (mass w s : ℂ) * K i i := by
  have he := hd {i} (by simpa using hv)
  rwa [incl_at,minor_at] at he

theorem vac_weight (hd : DetRep w s K) (hv : Varies w s i) :
    (mass w (no s i) : ℂ) = -(mass w s : ℂ) * (K i i - 1) := by
  have he := occ_weight hd hv
  have hh := congrArg Complex.ofReal (split_mass w s i)
  rw [Complex.ofReal_add] at hh
  linear_combination -hh - he

theorem occ_ne (hd : DetRep w s K) (hv : Varies w s i) : K i i ≠ 0 := by
  intro he
  have ht := occ_weight hd hv
  rw [he,mul_zero] at ht
  exact hv.1.ne' (Complex.ofReal_eq_zero.mp ht)

theorem vac_ne (hd : DetRep w s K) (hv : Varies w s i) : K i i - 1 ≠ 0 := by
  intro he
  have ht := vac_weight hd hv
  rw [he,mul_zero] at ht
  exact hv.2.ne' (Complex.ofReal_eq_zero.mp ht)

omit [DecidableEq ι] in
theorem pivot_herm (h : K.IsHermitian) {z : ℂ} (hz : conj z = z) (i : ι) :
    (pivot K i z).IsHermitian := by
  have ht (x y) : conj (K x y) = K y x := h.apply y x
  ext x y
  simp only [conjTranspose_apply,pivot,of_apply,Complex.star_def,map_sub,map_mul,
    map_inv₀, ht, hz]
  ring

theorem pin_formula (hd : DetRep w s K) (hv : Varies w s i)
    (I : Finset ι) (ht : ∀ j ∈ I, Varies w s j) (hi : i ∉ I) :
    (mass w (incl (yes s i) I) : ℂ) = (mass w s : ℂ) * (border K i I (K i i)).det := by
  rw [incl_yes,hd,insert_det K i I hi]
  simpa [ht] using And.intro hv ht

end Mimics.Cover
