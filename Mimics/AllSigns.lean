module

public import Mimics.SignedOdds

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {M L d : ℕ}
def signVector (S : Finset (Fin M)) (b : S → Bool) (i : Fin M) :=
  if h : i∈S then (if b ⟨i,h⟩ then (1:ℝ) else -1) else 0
theorem signs_sq (S : Finset (Fin M)) (b : S → Bool) :
    ∑ i, signVector S b i ^ 2 = S.card := by
  have he (i : Fin M) : signVector S b i ^ 2 = if i ∈ S then 1 else 0 := by
    unfold signVector;split_ifs <;> norm_num
  simp [he]
theorem choose_signs (S : Finset (Fin M)) (x : Fin M → ℝ) :
    ∃ b : S → Bool, ∑ i, signVector S b i*x i = ∑ i ∈ S, |x i| := by
  let b := fun i : S => decide (0 ≤ x i.val)
  refine ⟨b,?_⟩
  have he (i : Fin M) : signVector S b i*x i = if i∈S then |x i| else 0 := by
    by_cases hi : i∈S
    · by_cases h : 0≤x i
      · simp [signVector,b,hi,h,abs_of_nonneg h]
      · simp [signVector,b,hi,h,abs_of_neg (lt_of_not_ge h)]
    · simp [signVector,hi]
  simp [he]
theorem sign_tail (hd : 0<d) (hl : L ≤ 2*d) (S : Finset (Fin (2*d)))
    (hp : S.Nonempty) (b : S → Bool) :
    Pr (prob (2*d) L) (fun T => 2*(2*π)*S.card <
      |signedOdds hd (signVector S b) (bitsOf T)|) ≤ 2*exp (-2*S.card) := by
  let s := signVector S b
  let f := fun T => signedOdds hd s (bitsOf T)
  let q : ℝ := S.card
  let v := (2*π)^2*q
  let w := prob (2*d) L
  let u := 2*(2*π)*q
  have hq : 0<q := by unfold q;exact_mod_cast card_pos.mpr hp
  have hm : 0<2*d := by omega
  have hw := prob_law hm hl
  have hmass : Cover.mass w univ = 1 := hw.norm
  have hmean : ∑ T, w T*f T = 0 := signed_mean hd hl s
  have hb : ∑ j, |adjOdds hd s j| ^ 2 ≤ v := by
    apply (adjoint_bound hd s).trans
    unfold s v q;rw [signs_sq]
  have hmg (t : ℝ) : Cover.expVal w univ f t ≤ Cover.mass w univ * exp (t*0+t^2*v/2) := by
    rw [hmass,one_mul]
    apply le_trans (Cover.projection_mgf _ (fourier_orthogonal hl hm) (signed_osc hd s) t)
    change exp (t*(∑ T, w T*f T)+_ ) ≤ _
    rw [hmean]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg t)])
  have ht := Cover.chernoff hw.nn hmg (show 0<v by unfold v;positivity)
    (show 0<u by unfold u;positivity)
  have he : -(u^2)/(2*v) = -2*q := by unfold u v;field_simp
  rw [he,hmass,one_mul] at ht
  simp only [Cover.outside,sub_zero] at ht
  rw [pr_eq]
  exact ht

theorem all_signs (hd : 0<d) (hl : L ≤ 2*d) (S : Finset (Fin (2*d))) :
    Pr (prob (2*d) L) (fun T => 2*(2*π)*S.card <
      ∑ i ∈ S, |discreteOdds hd (bitsOf T) i|) ≤ 2^(S.card+1)*exp (-2*S.card) := by
  have hw := prob_law (by omega : 0<2*d) hl
  rcases eq_empty_or_nonempty S with he|hp
  · subst S
    simp [Pr,E]
  let A' := fun (b : S → Bool) T => 2*(2*π)*S.card < |signedOdds hd (signVector S b) (bitsOf T)|
  have he : 2^(S.card+1)*exp (-2*S.card) =
      ∑ _ : S → Bool, 2*exp (-2*S.card) := by
    simp [pow_succ,mul_assoc]
  rw [he]
  apply pr_bound hw univ A' _ (fun b _ => sign_tail hd hl S hp b)
  intro T ht
  obtain ⟨b,hb⟩ := choose_signs S (discreteOdds hd (bitsOf T))
  refine ⟨b,mem_univ _,?_⟩
  unfold A' signedOdds;rw [hb]
  exact ht.trans_le (le_abs_self _)

end Mimics.Cuts
