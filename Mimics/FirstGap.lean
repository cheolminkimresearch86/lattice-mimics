module

public import Mimics.Word

@[expose] public section
namespace Mimics.Parity

open Mimics.Gaps

theorem first_color {n d : ℕ} {N : Counts} (hd : d < n) (h : N ∈ run d) :
    ∃ l, configWord N n = color d :: l := by
  have he : (List.range d).filter (bits N) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have hv := h.1 i (by omega) (by exact_mod_cast List.mem_range.mp hi)
    simp [bits,hv]
  have ht : bits N d = true := decide_eq_true h.2
  unfold configWord word
  rw [show n = d + ((n-d-1)+1) by omega,List.range_add,List.filter_append,he,
    List.nil_append,List.range_succ_eq_map,List.map_cons,Nat.add_zero,
    List.filter_cons_of_pos ht,List.map_cons]
  exact ⟨_,rfl⟩

theorem no_first {n : ℕ} {N : Counts} (hn : ∀ j, N j ≤ 1)
    (he : ¬ ∃ d < n, N ∈ run d) : configWord N n = [] := by
  have hf : (List.range n).filter (bits N) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi ht
    have h : ∃ d : ℕ, d < n ∧ N d = 1 :=
      ⟨i,List.mem_range.mp hi,of_decide_eq_true ht⟩
    let d := Nat.find h
    have hd : d < n ∧ N d = 1 := Nat.find_spec h
    refine he ⟨d,hd.1,?_,hd.2⟩
    intro j hj hk
    have hn' : N j ≠ 1 := by
      intro h1
      exact Nat.find_min h (show j.toNat < d by omega)
        ⟨by omega,by simpa [Int.toNat_of_nonneg hj] using h1⟩
    have := hn j
    omega
  simp [configWord,word,hf]

theorem gap_run (N : Counts) (d : ℕ) :
    N ∈ gap (d+1) ↔ N 0 = 1 ∧ shift 1 N ∈ run d := by
  rw [shifted_run]
  rfl

theorem run_inj {N : Counts} {j k : ℕ} (hj : N ∈ run j) (hk : N ∈ run k) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · have h1 := hk.1 j (by omega) (by omega)
    have h2 := hj.2
    omega
  · exact h
  · have h1 := hj.1 k (by omega) (by omega)
    have h2 := hk.2
    omega

def score (n : ℕ) (N : Counts) : ℝ := line (configWord N n)
def size (n : ℕ) (N : Counts) : ℝ := (configWord N n).length
noncomputable def bonus (d : ℕ) (N : Counts) : ℝ :=
  if Odd d then 0 else (gap (d+1)).indicator (fun _ => 1) N

theorem size_step (N : Counts) (n : ℕ) :
    size (n+1) N = size n (shift 1 N) + (run 0).indicator (fun _ => 1) N := by
  have ht : N ∈ run 0 ↔ N 0 = 1 := by
    simp [run,vac]
    intro j hj hk
    omega
  by_cases h : N 0 = 1 <;> simp [size,tail_word,h,Set.indicator,ht]

theorem trigger (d : ℕ) (N : Counts) (hn : N ∈ gap (d+1)) :
    (edge (some false) (some (!color d)) : ℝ) = bonus d N := by
  by_cases hd : Odd d <;> simp [bonus,Set.indicator,hd,hn,edge,color]

theorem score_step {N : Counts} (hn : ∀ j, N j ≤ 1) (n : ℕ) :
    score (n+1) N = score n (shift 1 N) + ∑ j ∈ Finset.range n, bonus j N := by
  unfold score
  rw [tail_word]
  by_cases h : ∃ d < n, N ∈ gap (d+1)
  · obtain ⟨d,hd,hg⟩ := h
    obtain ⟨h0,hr⟩ := (gap_run _ _).mp hg
    obtain ⟨l,hl⟩ := first_color hd hr
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd),ite_eq_left h0,hl,
      ← trigger d N hg]
    · simp [line, steps_cons,edge,flip_steps,add_comm]
    · intro j _ hj
      have he : N ∉ gap (j+1) := fun he => hj (run_inj ((gap_run _ _).mp he).2 hr)
      simp [bonus,he]
  · have h0 : (∑ j ∈ Finset.range n, bonus j N) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have he : N ∉ gap (j+1) := fun he => h ⟨j,Finset.mem_range.mp hj,he⟩
      simp [bonus,he]
    rw [h0,add_zero]
    split
    next hi =>
      have he : ¬ ∃ j < n, shift 1 N ∈ run j := by
        rintro ⟨j,hj,hr⟩
        exact h ⟨j,hj,(gap_run _ _).mpr ⟨hi,hr⟩⟩
      rw [no_first (N := shift 1 N) (fun j => hn (j+1)) he]
      rfl
    next => rw [flip_line]

end Mimics.Parity
