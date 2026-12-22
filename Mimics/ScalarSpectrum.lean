module

public import Mimics.ScalarRoots

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


/-- A representation at all real arguments. Frequencies may appear
more than once, so no collection of like terms is needed. -/
def Degree (M d : ℕ) (P : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ) (c : ι → ℂ),
    (∀ i, |k i| ≤ (d:ℤ)) ∧
    ∀ x, (P x:ℂ) = ∑ i, c i * wave (2*(k i:ℝ)*angle M x)

theorem factor_split (M : ℕ) (z x : ℝ) (q : ℤ) :
    (factor M z x:ℂ) * wave ((q:ℝ)*angle M x) =
      (wave (-angle M z)/(2*Complex.I)) * wave (((q+1:ℤ):ℝ)*angle M x) +
      (-wave (angle M z)/(2*Complex.I)) * wave (((q-1:ℤ):ℝ)*angle M x) := by
  have hw (x : ℝ) : 2 * Complex.I * (sin x:ℂ) = wave x - wave (-x) := by
    simp only [wave,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_sin]
    ring
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 from mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [← mul_assoc,factor,hw,sub_mul,mul_add,← mul_assoc (2*Complex.I),
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    ← mul_assoc (2*Complex.I),mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    neg_mul,← sub_eq_add_neg,← wave_add,← wave_add,← wave_add,← wave_add]
  unfold angle
  push_cast
  congr 2 <;> ring

theorem expand_mask (M : ℕ) (Z : List ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ) (c : ι → ℂ),
    (∀ i, -(Z.length:ℤ) ≤ k i ∧ k i ≤ Z.length ∧ (k i-Z.length)%2=0) ∧
    ∀ x, (mask M Z x:ℂ) = ∑ i, c i * wave ((k i:ℝ)*angle M x) := by
  induction Z with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 1,by simp,?_⟩
    intro x
    simp [mask_nil]
  | cons z l ih =>
    obtain ⟨ι,inst,k,c,hk,hc⟩ := ih
    let A := wave (-angle M z) / (2*Complex.I)
    let B := -wave (angle M z) / (2*Complex.I)
    refine ⟨ι ⊕ ι,inferInstance,Sum.elim (fun i => k i+1) (fun i => k i-1),
      Sum.elim (fun i => c i*A) (fun i => c i*B),?_,?_⟩
    · rintro (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr,List.length_cons,
        Nat.cast_add,Nat.cast_one] <;> have := hk i <;> omega
    · intro x
      rw [mask_cons,Complex.ofReal_mul,hc,mul_sum,Fintype.sum_sum_type,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm,factor_split]
      simp only [Sum.elim_inl,Sum.elim_inr,A,B]
      ring

theorem mask_degree (M : ℕ) (Z : List ℝ) (he : Z.length%2=0) :
    Degree M (Z.length/2) (mask M Z) := by
  obtain ⟨ι,inst,k,c,hk,hc⟩ := expand_mask M Z
  refine ⟨ι,inst,fun i => k i/2,c,?_,?_⟩
  · intro i
    have := hk i
    dsimp only
    rw [abs_le]
    omega
  · intro x
    rw [hc]
    apply sum_congr rfl
    intro i _
    have := hk i
    have hx : (k i:ℝ) = 2*((k i/2:ℤ):ℝ) := by exact_mod_cast (show k i = 2*(k i/2) by omega)
    rw [hx]

theorem degree_periodic {M d : ℕ} {P : ℝ → ℝ} (hm : 0 < M) (hp : Degree M d P) :
    Function.Periodic P (M:ℝ) := by
  obtain ⟨ι,inst,k,c,_,hc⟩ := hp
  intro x
  apply Complex.ofReal_injective
  rw [hc,hc]
  apply sum_congr rfl
  intro i _
  have hx : (M:ℝ) ≠ 0 := by positivity
  have ha : 2*(k i:ℝ)*angle M (x+M) = 2*(k i:ℝ)*angle M x + 2*((k i:ℝ)*π) := by
    unfold angle
    field_simp
  rw [ha,wave_add,wave_period,mul_one]

end Mimics.Scalar
