module

public import Mimics.FreeSum

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}

open scoped ComplexOrder
variable {n r : ℕ}

variable {V : Matrix (Fin M) (Fin L) ℂ}

theorem extra_swap (V : Matrix (Fin M) (Fin L) ℂ) (v : Fin L → ℂ)
    (x : Fin t → Fin M) (i j : Fin t) :
    extra V v (x ∘ Equiv.swap i j) = extra V v x := by
  let e := Equiv.swap i.castSucc j.castSucc
  have he : pushRow (fun k => V (x (Equiv.swap i j k))) v = pushRow (fun k => V (x k)) v ∘ e := by
    funext k
    cases k using Fin.lastCases
    · simp [e,Equiv.swap_apply_def,Ne.symm (Fin.castSucc_ne_last i),Ne.symm (Fin.castSucc_ne_last j)]
    next l =>
      by_cases h : l = i
      · subst l; simp [e]
      by_cases g : l = j
      · subst l; simp [e]
      simp [e,Equiv.swap_apply_def,h,g]
  change massG (pushRow (fun k => V (x (Equiv.swap i j k))) v) = _
  rw [he,massG_perm];rfl

theorem extra_repeat (V : Matrix (Fin M) (Fin L) ℂ) (v : Fin L → ℂ)
    (x : Fin t → Fin M) (hx : ¬Function.Injective x) : extra V v x = 0 := by
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hx
  have h : (blockG (pushRow (V ∘ x) v)).det = 0 := by
    apply det_zero_of_row_eq (show i.castSucc ≠ j.castSucc from fun q => hne (Fin.castSucc_injective _ q))
    change blockG (pushRow (fun k => V (x k)) v) i.castSucc = blockG (pushRow (fun k => V (x k)) v) j.castSucc
    funext k
    simp [blockG,Matrix.mul_apply,he]
  simp [extra,massG,vol,h]

theorem extra_label (hv : Vᴴ * V = 1) (v : Fin M → Fin L → ℂ) (i : Fin t)
    (ht : t < L) :
    ∑ x : Fin t → Fin M, extra V (v (x i)) x =
      ∑ j, extra V (v j) (fun _ : Fin 1 => j) := by
  obtain ⟨k,ek⟩ : ∃ k, t = 1+k := ⟨t-1, by have := i.isLt; omega⟩
  subst t
  let o := Fin.castAdd k (0:Fin 1)
  let e := Equiv.swap i o
  rw [← Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl (Fin M)))]
  change ∑ x, extra V (v ((x ∘ e) i)) (x ∘ e) = _
  simp only [e,Function.comp_apply,Equiv.swap_apply_left,extra_swap]
  rw [split_sum (t:=1) (s:=k)]
  let f : Fin M ≃ (Fin 1 → Fin M) := ⟨fun j _ => j,fun w => w 0,fun _ => rfl,by
    intro w;funext j;rw [Subsingleton.elim j 0]⟩
  rw [← Equiv.sum_comp f]
  refine sum_congr rfl fun j _ => ?_
  simp only [o,Fin.append_left]
  exact extra_rows hv _ _ ht

theorem extra_total (hv : Vᴴ * V = 1) (v : Fin M → Fin L → ℂ) (ht : t < L) :
    ∑ x : Fin t → Fin M, ∑ j ∈ sitesOf x, extra V (v j) x =
      t * ∑ j, extra V (v j) (fun _ : Fin 1 => j) := by
  have hh (x : Fin t → Fin M) : ∑ j ∈ sitesOf x, extra V (v j) x =
      ∑ i, extra V (v (x i)) x := by
    by_cases hx : Function.Injective x
    · exact sum_image hx.injOn
    · simp [extra_repeat V _ x hx]
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [fun i : Fin t => extra_label hv v i ht]
  simp

end Mimics.Quad
