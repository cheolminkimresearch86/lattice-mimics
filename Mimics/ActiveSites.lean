module

public import Mimics.StartChange

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Scalar
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M a D : ℕ} (G : Blocks ι M)
def inner (a D : ℕ) (i : ι) := a ≤ G.pos i ∧ G.pos i+4 < a+D
def pair (a D : ℕ) (i : ι) : Finset ℕ :=
  if a ≤ G.pos i ∧ G.pos i+4 < a+D then {G.pos i-a,G.pos i+1-a} else ∅

omit [Fintype ι] [DecidableEq ι] in
theorem pair_mem (i : ι) (j : ℕ) :
    j ∈ pair G a D i ↔ inner G a D i ∧ (a+j=G.pos i ∨ a+j=G.pos i+1) := by
  unfold pair inner; split <;> simp <;> omega
omit [Fintype ι] [DecidableEq ι] in
theorem pair_disjoint (a D : ℕ) : Pairs D (pair G a D) := by
  constructor
  · intro i
    refine ⟨fun j hj => ?_,?_⟩
    · rw [pair_mem] at hj
      unfold inner at hj;rw [mem_range];omega
    · unfold pair;split
      · exact (card_insert_le _ _).trans (by simp)
      · simp
  · intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro k hi hj
    rw [pair_mem] at hi hj
    have := G.sep i j hij;omega

omit [DecidableEq ι] in
theorem spread_single {i : ι} {j : ℕ} (hj : j ∈ pair G a D i) (f : ι → ℝ) :
    spread (pair G a D) f j = f i := by
  rw [spread,sum_eq_single_of_mem i (mem_univ _),ite_eq_left hj]
  intro k _ hk
  exact ite_eq_right (fun he => disjoint_left.mp
    ((pair_disjoint G a D).2 (Set.mem_univ k) (Set.mem_univ i) hk) he hj)

omit [DecidableEq ι] in
theorem swap_change (T : Finset (Fin M)) (hc : Canon G T) (x : ι → Bool × Bool)
    (hm : a+D ≤ M) (live : ∀ i, (x i).1 ≠ (x i).2 →
      (x i) = (false,true) ∧ Eligible G T i ∧ inner G a D i)
    (j : ℕ) (hj : j<D) :
    A a D (turn G T (Prod.snd ∘ x)) j - A a D (turn G T (Prod.fst ∘ x)) j =
      spread (pair G a D) (fun i => bit (flipUp (x i))) j := by
  let d (u : ℕ) := spread (pair G a D) (fun i => bit (flipUp (x i))) (u-a)
  let X := Prod.fst ∘ x
  let Y := Prod.snd ∘ x
  have hw (i) (h : X i ≠ Y i) :
      WordAt (turn G T X) (G.pos i) false ∧ WordAt (turn G T Y) (G.pos i) true ∧
      d (G.pos i) = 1 ∧ d (G.pos i+1) = 1 ∧ G.pos i+4 < a+D := by
    obtain ⟨he,hi,h1,h2⟩ := live i h
    have ha := actual_word G T hc X i hi
    have hb := actual_word G T hc Y i hi
    rw [show X i = false by simp [X,he]] at ha
    rw [show Y i = true by simp [Y,he]] at hb
    refine ⟨ha,hb,?_,?_,h2⟩ <;> unfold d <;>
      rw [spread_single G (i:=i) (by rw [pair_mem];unfold inner;omega),he] <;> rfl
  have ht : Patch (turn G T X) (turn G T Y) a D (fun u => if a ≤ u then d u else 0) := by
    intro k hk hn
    let z : Fin M := ⟨k,hk⟩
    have hd : ¬ (Tog G X z ↔ Tog G Y z) := by
      intro he
      apply hn;apply Bool.eq_iff_iff.mpr
      change hit _ z.val = true ↔ hit _ z.val = true
      simp only [hit_fin,turn_at];split_ifs <;> tauto
    have hv : ∃ i, X i ≠ Y i ∧ (z = left G i ∨ z = right G i) := by
      by_contra! hh
      apply hd
      unfold Tog
      exact exists_congr fun i => by by_cases he : X i = Y i <;> simp [he,hh i]
    obtain ⟨i,h,hi⟩ := hv
    obtain ⟨h1,h2,h3,h4,h5⟩ := hw i h
    have ha := (live i h).2.2.1
    exact ⟨G.pos i,h1,h2,hi.imp (fun e => congrArg Fin.val e) (fun e => congrArg Fin.val e),
      by simp [ha,h3],by simp [ha.trans (Nat.le_succ _),h4],h5⟩
  have hu (u : ℕ) (h : (if a ≤ u then d u else 0) ≠ 0) :
      (if a ≤ u then d u else 0) = 1 ∧ ∃ v, WordAt (turn G T X) v false ∧
      WordAt (turn G T Y) v true ∧ v+4 < a+D ∧ (u=v ∨ u=v+1) := by
    split at h
    next ha =>
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
      split at hi
      next hj =>
        have hh : X i ≠ Y i := by
          intro he; simp [X,Y] at he; simp [flipUp,bit,he] at hi
        obtain ⟨h1,h2,h3,h4,h5⟩ := hw i hh
        have he : u=G.pos i ∨ u=G.pos i+1 := by rw [pair_mem] at hj;omega
        exact ⟨by rw [ite_eq_left ha];rcases he with rfl|rfl <;> assumption,_,h1,h2,h5,he⟩
      next => contradiction
    next => contradiction
  simpa only [ite_eq_left (Nat.le_add_right a j),d,Nat.add_sub_cancel_left] using
    point_change ht hm hu j hj

end Mimics.Cuts
