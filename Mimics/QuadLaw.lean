module

public import Mimics.QuadExpand
public import Mimics.RetentionLimit

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open Matrix Labels
variable {M L t s H : ℕ}


structure Rule (H s : ℕ) (x : Fin t → Fin M) (v : Fin M → ℝ) : Prop where
  nn : ∀ j, 0 ≤ v j
  exactness : Match (H+s-1) (base x) v

variable {x : Fin t → Fin M} {v : Fin M → ℝ} {V : (Fin t → Fin M) → Fin M → ℝ}

theorem unchanged (H s : ℕ) (x : Fin t → Fin M) : Rule H s x (base x) :=
  ⟨fun _ => sq_nonneg _, fun _ _ => rfl⟩

theorem grid_fixed (hm : 0 < M) (hl : L ≤ M) : Thin.Fixed (prob M L) L := by
  simpa only [prob,Fintype.card_fin] using Thin.fixed_projection (fourier_orthogonal hl hm)

theorem joint_nn (x : Fin t → Fin M) (hv : ∀ j, 0 ≤ V x j) (y : Fin s → Fin M) :
    0 ≤ joint V x y := by
  unfold joint front source
  exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => hv _))

theorem joint_simple (x : Fin t → Fin M) (y : Fin s → Fin M) (h : joint V x y ≠ 0) :
    Function.Injective x ∧ Function.Injective y := by
  constructor
  · rw [← alt_ne]
    exact fun he => h (by simp [joint,front,he])
  · rw [← alt_ne]
    exact fun he => h (by simp [joint,source,he])

theorem original_target (hm : 0 < M) (hl : t+s ≤ M) (x : Fin t → Fin M) :
    ∑ y : Fin s → Fin M, joint base x y = ordered (prob M (t+s)) x := by
  have hi : Function.Injective (Fin.castAdd s : Fin t → Fin (t+s)) :=
    fun _ _ h => Fin.ext (congrArg (@Fin.val (t+s)) h)
  rw [← arbitrary_rows (grid_fixed hm hl) _ hi x,sum_filter,split_sum]
  have hh (a : Fin t → Fin M) (b : Fin s → Fin M) :
      Fin.append a b ∘ Fin.castAdd s = a := by ext; simp
  simp_rw [hh,split_density hm hl]
  rw [sum_comm (f := fun a b => if a = x then joint base a b else 0)]
  simp

theorem target_marginal (hm : 0 < M) (hl : t+s ≤ M) (hv : Rule H s x (V x)) :
    ∑ y : Fin s → Fin M, joint V x y = ordered (prob M (t+s)) x := by
  rw [← original_target hm hl]
  simp only [joint,← mul_sum,source_mass hv.exactness]

theorem target_set_law (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x))
    (T : Finset (Fin M)) :
    (∑ x with sitesOf x = T, ∑ y : Fin s → Fin M, joint V x y) = Thin.dist M (t+s) t T := by
  simp_rw [fun x => target_marginal hm hl (hv x)]
  exact targets _ _ _

theorem joint_norm (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x)) :
    ∑ x, ∑ y : Fin s → Fin M, joint V x y = 1 := by
  simp_rw [fun x => target_marginal hm hl (hv x)]
  exact ordered_sum (grid_fixed hm hl) (Nat.le_add_right t s)

theorem joint_modes (hv : Rule H s x (V x)) (m : Fin s → ℤ) (hb : ∀ i, |m i| ≤ H) :
    ∑ y : Fin s → Fin M, (joint V x y : ℂ) * test m y =
    ∑ y : Fin s → Fin M, (joint base x y : ℂ) * test m y := by
  simp only [joint,Complex.ofReal_mul,mul_assoc,← mul_sum,source_modes hv.exactness m hb]

theorem all_modes (hm : 0 < M) (hl : t+s ≤ M) (hv : ∀ x, Rule H s x (V x))
    (m : Fin (t+s) → ℤ) (hb : ∀ i, |m i| ≤ H) :
    (∑ x, ∑ y : Fin s → Fin M, (joint V x y : ℂ) * test m (Fin.append x y)) =
    ∑ z, (ordered (prob M (t+s)) z : ℂ) * test m z := by
  rw [split_sum]
  refine sum_congr rfl fun x _ => ?_
  have he (y : Fin s → Fin M) :
      test m (Fin.append x y) = test (m ∘ Fin.castAdd s) x * test (m ∘ Fin.natAdd t) y := by
    rw [test,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rfl
  simp_rw [he,split_density hm hl,mul_left_comm _ (test (m ∘ Fin.castAdd s) x) _,← mul_sum]
  rw [joint_modes (hv x) (m ∘ Fin.natAdd t) (fun i => hb (Fin.natAdd t i))]

end Mimics.Quad
