module

public import Mimics.ForgetOrder

@[expose] public section
noncomputable section
namespace Mimics.Labels
open Finset Mimics.Cover Mimics.Thin Mimics.FiniteLaw
open scoped Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r L : ℕ} {w : Weight ι}

theorem ordered_perm (w : Weight ι) (x : Fin r → ι) (e : Equiv.Perm (Fin r)) :
    ordered w (x ∘ e) = ordered w x := by
  have he : sitesOf (x ∘ e) = sitesOf x := by
    rw [sitesOf,sitesOf,← image_image, image_univ_of_surjective e.surjective]
  simp only [ordered,permMass,he]

theorem invariant (w : Weight ι) (e : Equiv.Perm (Fin r)) (G : (Fin r → ι) → ℝ) :
    ∑ x, ordered w x * G x = ∑ x, ordered w x * G (x ∘ e) := by
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ι)) _ _ fun x => ?_
  change ordered w x * G (x ∘ e) = ordered w (x ∘ e) * G (x ∘ e)
  rw [ordered_perm]

theorem restrict_mean (hw : Fixed w L) {n : ℕ} (h : r ≤ n) (hn : n ≤ L)
    (f : Fin r → Fin n) (hf : Function.Injective f) (G : (Fin r → ι) → ℝ) :
    ∑ x, ordered w x * G (x ∘ f) = ∑ y, ordered w y * G y := by
  induction n,h using Nat.le_induction with
  | base => exact (invariant w (Equiv.ofBijective f hf.bijective_of_finite) G).symm
  | succ n h ih =>
    obtain ⟨j,hj⟩ : ∃ j, ∀ i, f i ≠ j := by
      by_contra! ht
      have he := Fintype.card_le_of_surjective f ht
      simp at he
      omega
    let e := Equiv.swap j (0 : Fin (n+1))
    have hnz (i) : e (f i) ≠ 0 := fun he => hj i
      (e.injective (he.trans (Equiv.swap_apply_left j 0).symm))
    let g (i) := (e (f i)).pred (hnz i)
    have he (i) : (g i).succ = e (f i) := Fin.succ_pred _ _
    have hg : Function.Injective g := by
      intro a b h
      apply hf
      apply e.injective
      rw [← he,← he b,h]
    rw [invariant w e (fun x => G (x ∘ f)),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),Fintype.sum_prod_type,
      sum_comm,← ih (by omega) g hg]
    refine sum_congr rfl fun x _ => ?_
    have ha (a : ι) : ((Fin.cons a x : Fin (n+1) → ι) ∘ e) ∘ f = x ∘ g := by
      funext i
      simp [Function.comp_apply,← he]
    simp only [Fin.consEquiv_apply,ha,← sum_mul,drop_first hw (show n < L by omega)]

theorem arbitrary_rows (hw : Fixed w L) (f : Fin r → Fin L) (hf : Function.Injective f)
    (y : Fin r → ι) :
    ∑ x with x ∘ f = y, ordered w x = ordered w y := by
  have hr : r ≤ L := by simpa using Fintype.card_le_of_injective f hf
  have ht := restrict_mean hw hr le_rfl f hf (fun z => if z = y then 1 else 0)
  simpa [sum_filter] using ht

end Mimics.Labels
