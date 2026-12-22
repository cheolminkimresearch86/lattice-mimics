module

public import Mimics.TwinSupply

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Cycle
variable {N M L r l : ℕ}
abbrev Cand (N : ℕ) := Fin ((4*N-8)/256+1)
structure Size (N M : ℕ) : Prop where
  large : 4 ≤ N
  wide : 100*N < M

def grid (h : Size N M) : Blocks (Cand N) M where
  pos i := 3+256*i.val
  room i := by have := h.wide; have := h.large;omega
  sep i j hn := by rw [Ne,Fin.ext_iff] at hn;omega

theorem grid_sparse (h : Size N M) : Sparse (grid h) := by
  unfold Sparse grid
  dsimp
  constructor
  · intro i j hn; have he : i.val ≠ j.val := fun e => hn (Fin.ext e);omega
  · intro i; have := h.wide; have := h.large;omega

def slot (h : Size N M) (r l : ℕ) :=
  univ.filter fun i => (grid h).pos i+1 ∈ Ico r (r+l)
theorem slot_mem (h : Size N M) (i : Cand N) :
    i ∈ slot h r l ↔ r ≤ 4+256*i.val ∧ 4+256*i.val < r+l := by
  simp [slot,grid]; omega

def succC (i : Cand N) : Cand N := if h : i.val+1 < (4*N-8)/256+1 then ⟨i.val+1,h⟩ else i
def selectC (hl : 2048 ≤ l) (hr : r+l ≤ 4*N+1) (k : Fin (l/1024)) : Cand N :=
  ⟨2*(r/512+1+k.val),by omega⟩

theorem select_grid (h : Size N M) (hl : 2048 ≤ l) (hr : r+l ≤ 4*N+1) :
    let f := selectC hl hr
    let G := grid h
    Function.Injective f ∧ univ.image f ⊆ slot h r l ∧
    (∀ i ∈ univ.image f, G.pos (succC i) = G.pos i + 256) ∧
    (∀ k, G.pos (f k) + 260 < M) ∧
    (∀ i j, i ≠ j → G.pos (f i) + 260 < G.pos (f j) ∨ G.pos (f j) + 260 < G.pos (f i)) := by
  intro f G
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j he
    rw [Fin.ext_iff] at he ⊢
    simp only [f,selectC] at he;omega
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [slot_mem]; simp only [f,selectC];omega
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    simp only [succC,f,selectC,G,grid];split <;> dsimp <;> omega
  · intro i; have := h.wide
    simp only [G,grid,f,selectC];omega
  · intro i j hn
    rw [Ne,Fin.ext_iff] at hn
    simp only [G,grid,f,selectC];omega

theorem slot_mono {ι : Type} {s t : Finset ι} (hs : s ⊆ t) (p : ι → ℝ) (d : ℝ) :
    supply s d p ≤ supply t d p :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ind_nn _

def decay (η : ℝ) := min (η^2/(2048*522)) (η/(2048*16))
theorem decay_pos {η : ℝ} (h : 0 < η) : 0 < decay η := by unfold decay;positivity
def exposure (h : Size N M) (hl : L ≤ M) :=
  cycleExposure (grid h) (Nat.zero_lt_of_lt h.wide) hl (interaction (grid h))

theorem supply_interval (h : Size N M) (hL : L ≤ M) {η : ℝ} (hη : 0 < η)
    (he : 2*η ≤ E (prob M L) (hitTwin (Nat.zero_lt_of_lt h.wide) 0))
    (hl : 2048 ≤ l) (hr : r+l ≤ 4*N+1) :
    Pr (exposure h hL).w (fun z => supply (slot h r l) (floorP (η/2048/96))
      ((exposure h hL).p z) < η/2048 * l/4) ≤ 5*exp (-(decay η)*l) := by
  let f := selectC hl hr
  let I := univ.image f
  let G := grid h
  have hm := Nat.zero_lt_of_lt h.wide
  obtain ⟨hf,hi,hj,hk,hb⟩ := select_grid h hl hr
  have hu : (I.card:ℝ) ≤ l := by
    unfold I f
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]
    exact_mod_cast (by omega : l / 1024 ≤ l)
  have hv := supply_bound G hm hL (grid_sparse h) I succC hj (show 0<η/2048 by positivity) hu
  have ht := twin_tail hm hL (G.pos ∘ f) (by omega) (block_inj hm _ hk hb) hη he
  have hq : (l:ℝ) ≤ 2048*((l/1024:ℕ):ℝ) := by exact_mod_cast (by omega : l ≤ 2048*(l/1024))
  have hh : Pr (prob M L) (fun U => countMix G I succC U < η/2048*l) ≤
      exp (-((l/1024:ℕ):ℝ)*η^2/522)*2 := by
    refine (monoPr (prob_law hm hL) ?_).trans ht
    intro U hu'
    exact (twin_mix hm G U f hf succC hj).trans_lt (hu'.trans_le
      (by nlinarith [mul_le_mul_of_nonneg_left hq hη.le]))
  refine (monoPr (exposure h hL).hw (fun z hz =>
    lt_of_le_of_lt (slot_mono hi ((exposure h hL).p z) _) hz)).trans (hv.trans ?_)
  have h1 : exp (-((l/1024:ℕ):ℝ)*η^2/522) ≤ exp (-(decay η)*l) := by
    rw [exp_le_exp]
    unfold decay
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg η),
      mul_le_mul_of_nonneg_right (min_le_left (η^2/(2048*522)) (η/(2048*16))) (Nat.cast_nonneg l)]
  have h2 : exp (-(η/2048*l)/16) ≤ exp (-(decay η)*l) := by
    rw [exp_le_exp]
    unfold decay
    linarith [mul_le_mul_of_nonneg_right (min_le_right (η^2/(2048*522)) (η/(2048*16))) (Nat.cast_nonneg l)]
  linarith only [h1,h2,hh]

end Mimics.Cuts
