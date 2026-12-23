module

public import Mimics.SevenStarts

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Seven
open Cuts
set_option maxHeartbeats 800000

open Scalar
open Parity
variable {M a D : ℕ} {T U : Finset (Fin M)}
def Patch (T U : Finset (Fin M)) (a D : ℕ) (d : ℕ → ℝ) :=
  ∀ k, k < M → hit T k ≠ hit U k → ∃ u, WordAt T u false ∧ WordAt U u true ∧
    (k=u+1 ∨ k=u+2 ∨ k=u+4 ∨ k=u+5) ∧ d u = 1 ∧ d (u+5) = 1 ∧ u+6 < a+D

theorem heads (T U : Finset (Fin M)) (b n : ℕ) (hnm : b+n ≤ M)
    (ha : ∀ k, k < M → hit T k ≠ hit U k → b ≤ k → ∃ j, b ≤ j ∧ j < k ∧ hit T j = true) :
    (arc T b n).head? = (arc U b n).head? := by
  have aux (k : ℕ) (hk : k < b+n) (hb : b ≤ k) (hn : hit T k ≠ hit U k) :
      ∃ j, b ≤ j ∧ j < k ∧ hit T j = true := by
    exact ha k (by omega) hn hb
  clear ha
  induction n generalizing b with
  | zero => simp [arc_nil]
  | succ n ih =>
    have he : hit T b = hit U b := by
      by_contra hn
      obtain ⟨j,hj,hk,_⟩ := aux b (by omega) le_rfl hn
      omega
    rw [arc_cons,arc_cons,← he]
    split
    · rfl
    next hh =>
      apply ih (b+1) (by omega)
      intro k hk hb hn
      obtain ⟨j,hj,hk',ht⟩ := aux k (by omega) (by omega) hn
      have hne : j≠b := fun e => hh (e ▸ ht)
      exact ⟨j,by omega,hk',ht⟩

theorem point_change {d : ℕ → ℝ} (h : Patch T U a D d) (hm : a+D ≤ M)
    (hi : ∀ u, d u ≠ 0 → d u = 1 ∧ ∃ v, WordAt T v false ∧ WordAt U v true ∧
      v+6 < a+D ∧ (u=v ∨ u=v+5)) (j : ℕ) (hj : j<D) :
    A a D U j - A a D T j = d (a+j) := by
  let z := a+j
  have he (S : Finset (Fin M)) : A a D S j = start S z (D-(j+1)) := by
    rw [A,start,show D-(j+1)+1=D-j by omega,show z+1=a+(j+1) by unfold z;omega]
  rw [he,he]
  have hz : z = a+j := rfl
  change _ = d z
  by_cases hd : d z = 0
  · rw [hd]
    by_cases inside : ∃ v, WordAt T v false ∧ WordAt U v true ∧ v+6 < a+D ∧
        d v = 1 ∧ d (v+5) = 1 ∧ v ≤ z ∧ z < v+6
    · obtain ⟨v,ht,hu,hv,h1,h5,hv',he'⟩ := inside
      have hn : z≠v := by intro e;rw [e,h1] at hd;norm_num at hd
      have hn' : z≠v+5 := by intro e;rw [e,h5] at hd;norm_num at hd
      have heq : z=v+1 ∨ z=v+2 ∨ z=v+3 ∨ z=v+4 := by omega
      rcases heq with hq|hq|hq|hq
      · rw [hq,show D-(j+1)=(D-j-6)+5 by omega,(two_starts ht _).2.1,(two_starts hu _).2.1,sub_self]
      · rw [hq,show D-(j+1)=(D-j-5)+4 by omega,(two_starts ht _).2.2.1,(two_starts hu _).2.2.1,sub_self]
      · rw [hq,show D-(j+1)=(D-j-4)+3 by omega,(two_starts ht _).2.2.2.1,(two_starts hu _).2.2.2.1,sub_self]
      · rw [hq,show D-(j+1)=(D-j-3)+2 by omega,(two_starts ht _).2.2.2.2.1,(two_starts hu _).2.2.2.2.1,sub_self]
    have nh (k : ℕ) (hk : k<M) (hn : hit T k ≠ hit U k) (hz' : z ≤ k) :
        ∃ l, z+1 ≤ l ∧ l < k ∧ hit T l = true := by
      obtain ⟨v,ht,hu,hk',h1,h5,hr⟩ := h k hk hn
      by_cases hv : v≤z
      · exact False.elim (inside ⟨v,ht,hu,hr,h1,h5,hv,by omega⟩)
      exact ⟨v,by omega,by omega,ht.1⟩
    have hz' : hit T z = hit U z := by
      by_contra h'
      obtain ⟨k,hk,hk',_⟩ := nh z (by omega) h' le_rfl
      omega
    rw [start_at,start_at,hz',heads T U (z+1) _ (by omega)
      (fun k hk hn hk' => nh k hk hn (by omega)),sub_self]
  · obtain ⟨heq,v,ht,hu,hv,hk⟩ := hi z hd
    rw [heq]
    rcases hk with hk|hk
    · rw [hk,show D-(j+1)=(D-j-7)+6 by omega,(two_starts ht _).1,(two_starts hu _).1];simp [bit]
    · rw [hk,show D-(j+1)=(D-j-2)+1 by omega,(two_starts ht _).2.2.2.2.2,(two_starts hu _).2.2.2.2.2];simp [bit]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : Blocks ι M)
def inner (a D : ℕ) (i : ι) := a ≤ G.pos i ∧ G.pos i+6 < a+D
def pair (a D : ℕ) (i : ι) : Finset ℕ :=
  if a ≤ G.pos i ∧ G.pos i+6 < a+D then {G.pos i-a,G.pos i+5-a} else ∅

omit [Fintype ι] [DecidableEq ι] in
theorem pair_mem (i : ι) (j : ℕ) :
    j ∈ pair G a D i ↔ inner G a D i ∧ (a+j=G.pos i ∨ a+j=G.pos i+5) := by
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
      d (G.pos i) = 1 ∧ d (G.pos i+5) = 1 ∧ G.pos i+6 < a+D := by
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
    have hv : ∃ i, X i ≠ Y i ∧ (z = left G i ∨ z = right G i ∨ z = atB G i 4 ∨ z = atB G i 5) := by
      by_contra! hh
      apply hd
      unfold Tog
      exact exists_congr fun i => by by_cases he : X i = Y i <;> simp [he,hh i]
    obtain ⟨i,h,hi⟩ := hv
    obtain ⟨h1,h2,h3,h4,h5⟩ := hw i h
    have ha := (live i h).2.2.1
    exact ⟨G.pos i,h1,h2,by rcases hi with e|e|e|e <;> have := congrArg Fin.val e <;> simp only [z,left,right,atB] at this <;> omega,
      by simp [ha,h3],by simp [ha.trans (Nat.le_add_right _ 5),h4],h5⟩
  have hu (u : ℕ) (h : (if a ≤ u then d u else 0) ≠ 0) :
      (if a ≤ u then d u else 0) = 1 ∧ ∃ v, WordAt (turn G T X) v false ∧
      WordAt (turn G T Y) v true ∧ v+6 < a+D ∧ (u=v ∨ u=v+5) := by
    split at h
    next ha =>
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
      split at hi
      next hj =>
        have hh : X i ≠ Y i := by
          intro he; simp [X,Y] at he; simp [flipUp,bit,he] at hi
        obtain ⟨h1,h2,h3,h4,h5⟩ := hw i hh
        have he : u=G.pos i ∨ u=G.pos i+5 := by rw [pair_mem] at hj;omega
        exact ⟨by rw [ite_eq_left ha];rcases he with rfl|rfl <;> assumption,_,h1,h2,h5,he⟩
      next => contradiction
    next => contradiction
  simpa only [ite_eq_left (Nat.le_add_right a j),d,Nat.add_sub_cancel_left] using
    point_change ht hm hu j hj

end Mimics.Seven
