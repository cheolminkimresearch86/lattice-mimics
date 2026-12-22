module

public import Mimics.QuadLaw

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


variable {r : ℕ} {V : (Fin t → Fin M) → Fin M → ℝ}

theorem extend_modes (f : Fin r → Fin L) (hf : Function.Injective f)
    (m : Fin r → ℤ) (hb : ∀ i, |m i| ≤ H) :
    (∀ k, |Function.extend f m 0 k| ≤ H) ∧
    ∀ z : Fin L → Fin M, test (Function.extend f m 0) z = test m (z ∘ f) := by
  constructor
  · intro k
    by_cases h : ∃ i, f i = k
    · obtain ⟨i,rfl⟩ := h
      rw [hf.extend_apply]
      exact hb i
    · rw [Function.extend_apply' _ _ _ h]
      simp
  · intro z
    unfold test
    rw [← prod_extend_one_of_injective (fun i => mode (m i) ((z ∘ f) i)) hf
      (fun i => mem_univ (f i))]
    refine prod_congr rfl fun k _ => ?_
    by_cases h : ∃ i, f i = k
    · obtain ⟨i,rfl⟩ := h
      rw [hf.extend_apply,hf.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
      simp

theorem injected_modes (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x))
    (f : Fin r → Fin (t+s)) (hf : Function.Injective f)
    (m : Fin r → ℤ) (hb : ∀ i, |m i| ≤ H) :
    (∑ x, ∑ y : Fin s → Fin M, (joint V x y : ℂ) * test m (Fin.append x y ∘ f)) =
    ∑ z : Fin (t+s) → Fin M, (ordered (prob M (t+s)) z : ℂ) * test m (z ∘ f) := by
  obtain ⟨hg,he⟩ := extend_modes (M:=M) f hf m hb
  simpa only [he] using all_modes hm hl hv _ hg

def factorialTest (m : Fin r → ℤ) (z : Fin L → Fin M) :=
  ∑ f : Fin r ↪ Fin L, test m (z ∘ f)

theorem factorial_modes (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x))
    (m : Fin r → ℤ) (hb : ∀ i, |m i| ≤ H) :
    (∑ x, ∑ y : Fin s → Fin M, (joint V x y : ℂ) * factorialTest m (Fin.append x y)) =
    ∑ z : Fin (t+s) → Fin M, (ordered (prob M (t+s)) z : ℂ) * factorialTest m z := by
  simp only [factorialTest,mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun f _ => injected_modes hm hl hv f f.injective m hb

def occ (z : Fin L → Fin M) (j : Fin M) := ∑ i, if z i = j then 1 else (0:ℕ)

theorem occ_simple (z : Fin L → Fin M) (hz : Function.Injective z) (j : Fin M) :
    occ z j = if j ∈ sitesOf z then 1 else 0 := by
  by_cases h : j ∈ sitesOf z
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp only [occ,h,ite_eq_left, hz.eq_iff]
    simp
  · have hn : ∀ i, z i ≠ j := fun i hi => h (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    simp [occ,h,hn]

theorem occ_split (x : Fin t → Fin M) (y : Fin s → Fin M) (j : Fin M) :
    occ (Fin.append x y) j = occ x j + occ y j := by
  simp only [occ,Fin.sum_univ_add (a:=t) (b:=s), Fin.append_left,Fin.append_right]

theorem at_most_two (x : Fin t → Fin M) (y : Fin s → Fin M)
    (h : joint V x y ≠ 0) (j : Fin M) : occ (Fin.append x y) j ≤ 2 := by
  obtain ⟨hx,hy⟩ := joint_simple x y h
  rw [occ_split,occ_simple _ hx,occ_simple _ hy]
  split_ifs <;> decide

theorem lemma_5_1 (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x)) :
    (∀ x, ∀ y : Fin s → Fin M, 0 ≤ joint V x y) ∧
    (∑ x, ∑ y : Fin s → Fin M, joint V x y = 1) ∧
    (∀ x, ∀ y : Fin s → Fin M, joint V x y ≠ 0 → ∀ j, occ (Fin.append x y) j ≤ 2) ∧
    (∀ m : Fin (t+s) → ℤ, (∀ i, |m i| ≤ H) →
      (∑ x, ∑ y : Fin s → Fin M, (joint V x y : ℂ) * test m (Fin.append x y)) =
        ∑ z : Fin (t+s) → Fin M, (ordered (prob M (t+s)) z : ℂ) * test m z) ∧
    (∀ r, ∀ m : Fin r → ℤ, (∀ i, |m i| ≤ H) →
      (∑ x, ∑ y : Fin s → Fin M, (joint V x y : ℂ) * factorialTest m (Fin.append x y)) =
        ∑ z : Fin (t+s) → Fin M, (ordered (prob M (t+s)) z : ℂ) * factorialTest m z) :=
  ⟨fun x => joint_nn x (hv x).nn, joint_norm hm hl hv, fun x y => at_most_two x y,
    all_modes hm hl hv, fun _ => factorial_modes hm hl hv⟩

end Mimics.Quad
