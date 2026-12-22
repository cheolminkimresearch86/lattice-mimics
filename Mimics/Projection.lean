module

public import Mimics.MinorLaw

@[expose] public section
/-! Paper I §2.2. Projection atoms are supported on bases. This proves the
squared-minor Cauchy–Binet identity and all inclusion marginals at once. -/
noncomputable section
open Matrix Finset
open scoped Matrix
namespace Mimics.FiniteLaw

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem selected_rank (A K : Matrix ι ι ℂ) (S : Finset ι) (h : A.det ≠ 0)
    (hs : ∀ i ∈ S, ∀ j, A i j = K i j) : S.card ≤ K.rank := by
  classical
  let D : Matrix ι ι ℂ := diagonal fun i => if i ∈ S then 1 else 0
  have he : D * A = D * K := by
    ext i j
    by_cases hi : i ∈ S
    · simp [D, hi, hs i hi j]
    · simp [D, hi]
  have hc : D.rank = S.card := by
    unfold D
    rw [rank_diagonal]
    simp
  rw [← hc, ← rank_mul_eq_left_of_det_ne_zero A D h, he]
  exact rank_mul_le_right _ _

variable (V : Matrix ι κ ℂ)

theorem support_card (hv : Vᴴ * V = 1) (S : Finset ι) (hs : atom (V * Vᴴ) S ≠ 0) :
    S.card = Fintype.card κ := by
  let K := V * Vᴴ
  have hv' : V.rank = Fintype.card κ := by
    apply le_antisymm (rank_le_card_width _)
    simpa only [hv, rank_one] using rank_mul_le_right Vᴴ V
  have hz : (1 - K) * V = 0 := by
    simp [K, Matrix.sub_mul, Matrix.mul_assoc, hv]
  have hu := rank_add_rank_le_card_of_mul_eq_zero hz
  have h1 := selected_rank (rows K ∅ S) K S hs (by
    intro i hi j
    simp [rows, hi])
  have h2 := selected_rank (rows K ∅ S) (1 - K) Sᶜ hs (by
    intro i hi j
    simp [rows, mem_compl.mp hi])
  have h3 : K.rank ≤ V.rank := rank_mul_le_left _ _
  have h4 := Finset.card_add_card_compl S
  omega

theorem atom_on_base (hv : Vᴴ * V = 1) (S : Finset ι) (hS : S.card = Fintype.card κ) :
    atom (V * Vᴴ) S = minor (V * Vᴴ) S := by
  rw [← inclusion, sum_eq_single_of_mem S (by simp)]
  intro T ht hne
  by_contra h
  exact hne (Finset.eq_of_subset_of_card_le (mem_filter.mp ht).2
    ((support_card V hv T h).trans hS.symm).le).symm

omit [Fintype ι] [DecidableEq κ] in
/-- The row order is arbitrary. The proof also gives independence of its choice. -/
theorem minor_sq (S : Finset ι) (e : S ≃ κ) :
    minor (V * Vᴴ) S = ((‖(V.submatrix Subtype.val e).det‖ ^ 2 : ℝ) : ℂ) := by
  let W : Matrix S S ℂ := V.submatrix Subtype.val e
  have hw : (V * Vᴴ).submatrix (fun i : S => i.val) Subtype.val = W * Wᴴ :=
    (submatrix_mul_equiv V Vᴴ Subtype.val e Subtype.val).symm
  unfold minor
  rw [hw, Matrix.det_mul, Matrix.det_conjTranspose]
  exact (Complex.mul_conj W.det).trans (by rw [Complex.normSq_eq_norm_sq])

def weight (S : Finset ι) : ℝ :=
  if h : S.card = Fintype.card κ then
    ‖(V.submatrix (fun i : S => i.val)
      (Fintype.equivOfCardEq (show Fintype.card S = Fintype.card κ by simpa using h))).det‖ ^ 2
  else 0

omit [Fintype ι] [DecidableEq κ] in
theorem weight_nonneg (S : Finset ι) : 0 ≤ weight V S := by
  unfold weight
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem weight_atom (hv : Vᴴ * V = 1) (S : Finset ι) :
    (weight V S : ℂ) = atom (V * Vᴴ) S := by
  unfold weight
  split
  next h =>
    rw [atom_on_base V hv S h]
    exact (minor_sq V S _).symm
  next h =>
    rw [Complex.ofReal_zero]
    by_contra he
    exact h (support_card V hv S (Ne.symm he))

theorem weight_order (hv : Vᴴ * V = 1) (S : Finset ι) (e : S ≃ κ) :
    weight V S = ‖(V.submatrix Subtype.val e).det‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [weight_atom V hv, atom_on_base V hv S (by simpa using Fintype.card_congr e), minor_sq V S e]

theorem weight_sum (hv : Vᴴ * V = 1) : ∑ S : Finset ι, weight V S = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, weight_atom V hv, normalized, Complex.ofReal_one]

theorem cauchy_binet (hv : Vᴴ * V = 1) :
    ∑ S : Finset ι with S.card = Fintype.card κ, weight V S = 1 := by
  rw [← weight_sum V hv]
  exact sum_subset (subset_univ _) fun S _ hs => by
    have h : S.card ≠ Fintype.card κ := by simpa using hs
    simp [weight, h]

theorem weight_inclusion (hv : Vᴴ * V = 1) (I : Finset ι) :
    ((∑ S : Finset ι with I ⊆ S, weight V S : ℝ) : ℂ) = minor (V * Vᴴ) I := by
  simp only [Complex.ofReal_sum, weight_atom V hv, inclusion]

theorem oversize (hv : Vᴴ * V = 1) (I : Finset ι) (hi : Fintype.card κ < I.card) :
    minor (V * Vᴴ) I = 0 := by
  rw [← inclusion]
  apply sum_eq_zero
  intro S hs
  by_contra h
  exact hi.not_ge ((card_le_card (mem_filter.mp hs).2).trans_eq (support_card V hv S h))

end Mimics.FiniteLaw
