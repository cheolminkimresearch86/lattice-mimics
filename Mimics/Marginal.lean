module

public import Mimics.LabelSelect

@[expose] public section
noncomputable section
namespace Mimics.Labels
open Finset Mimics.Cover Mimics.Thin Mimics.FiniteLaw
open scoped Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r L : ℕ} {w : Weight ι}

omit [Fintype ι] in
theorem full_sites (x : Fin r → ι) :
    (sitesOf x).card = r ↔ Function.Injective x := by
  simpa [sitesOf] using (card_image_iff (s := univ) (f := x))

theorem ordered_at (hw : Fixed w L) (x : Fin r → ι) (hx : Function.Injective x) :
    ordered w x = (∑ S with sitesOf x ⊆ S, w S) / (L.descFactorial r : ℝ) := by
  rw [ordered,sum_filter,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro S _
  by_cases h : w S = 0
  · simp [h]
  · by_cases hs : sitesOf x ⊆ S <;>
      simp [permMass,(full_sites x).mpr hx,hw.rank S h,hs]

theorem ordered_repeat (w : Weight ι) (x : Fin r → ι) (hx : ¬Function.Injective x) :
    ordered w x = 0 := by
  simp [ordered,permMass,full_sites,hx]

theorem final_mass (hw : Fixed w L) (x : Fin L → ι) :
    ordered w x = w (sitesOf x) / (L.factorial : ℝ) := by
  by_cases h : Function.Injective x
  · rw [ordered_at hw x h,Nat.descFactorial_self]
    congr 1
    refine sum_eq_single (sitesOf x) ?_ (by simp)
    intro S hs he
    by_contra hn
    have hu := eq_of_subset_of_card_le (mem_filter.mp hs).2
      ((hw.rank S hn).trans ((full_sites x).mpr h).symm).le
    exact he hu.symm
  · have : w (sitesOf x) = 0 := by
      by_contra hn
      exact h ((full_sites x).mp (hw.rank _ hn))
    rw [ordered_repeat _ _ h,this,zero_div]

omit [Fintype ι] in
def index (x : Fin r → ι) (hx : Function.Injective x) : Fin r ≃ sitesOf x :=
  Equiv.ofBijective (fun i => ⟨x i,mem_image_of_mem x (mem_univ i)⟩)
    ⟨fun _ _ h => hx (congrArg Subtype.val h),fun j => by
      obtain ⟨i,_,hi⟩ := mem_image.mp j.property
      exact ⟨i,Subtype.ext hi⟩⟩

theorem determinant {κ : Type} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ}
    (hv : Vᴴ * V = 1) (x : Fin r → ι) :
    (ordered (weight V) x : ℂ) =
      ((V * Vᴴ).submatrix x x).det / ((Fintype.card κ).descFactorial r : ℂ) := by
  by_cases hx : Function.Injective x
  · rw [ordered_at (fixed_projection hv) x hx,Complex.ofReal_div,
      Complex.ofReal_natCast,weight_inclusion V hv,minor,← Matrix.det_submatrix_equiv_self
        (index x hx)]
    rfl
  · obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hx
    have hd : ((V * Vᴴ).submatrix x x).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext k; simp [he])
    simp [ordered_repeat _ _ hx,hd]

theorem full_density {V : Matrix ι (Fin L) ℂ} (hv : Vᴴ * V = 1) (x : Fin L → ι) :
    ordered (weight V) x = ‖(V.submatrix x id).det‖^2 / (L.factorial : ℝ) := by
  apply Complex.ofReal_injective
  rw [determinant hv,Fintype.card_fin,Nat.descFactorial_self,Complex.ofReal_div,
    Complex.ofReal_natCast]
  have he : (V * Vᴴ).submatrix x x = (V.submatrix x id) * (V.submatrix x id)ᴴ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [he,Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Mimics.Labels
