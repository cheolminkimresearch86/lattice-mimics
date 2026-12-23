module
public import Mimics.RayLimit
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

theorem inner_append (Y Z : List ℝ) (x : ℝ) :
    innerPoly (Y++Z) x = innerPoly Y x * innerPoly Z x := by
  simp only [innerPoly,List.map_append,List.prod_append]

theorem list_test (hd : 0 < d) (Z : List ℝ) (x y : ℝ) (hy : ∀ r ∈ Z, d ≤ |y-r|) :
    |innerPoly Z x| ≤ |innerPoly Z y| * exp (evalRoots Z (test d x y)) := by
  induction Z with
  | nil => simp [innerPoly,evalRoots]
  | cons s Z ih =>
    have hs := hy s List.mem_cons_self
    have h := ih fun r hr => hy r (List.mem_cons_of_mem _ hr)
    have hw : |x-s| ≤ |y-s| * exp (test d x y s) := by
      rw [test,exp_sub,exp_log (cap_pos hd _ _),exp_log (cap_pos hd _ _),
        show cap d y s = |y-s| by rw [cap,max_eq_right hs],
        mul_div_cancel₀ _ (hd.trans_le hs).ne']
      exact le_max_right _ _
    change |(x-s)*innerPoly Z x| ≤ |(y-s)*innerPoly Z y| *
      exp (test d x y s + evalRoots Z (test d x y))
    rw [abs_mul,abs_mul,exp_add,mul_mul_mul_comm]
    exact mul_le_mul hw h (abs_nonneg _) (by positivity)

theorem ray_distance {A : ℝ} (h : RayData N n K ρ S u v A) (hs : S ⊆ Pattern.win n)
    (ht : S.Nonempty) (hk : 2 ≤ K) (hi : i ∈ S) (k : ℕ) :
    ∀ r ∈ truncation n K S u v k, 1 ≤ |(i:ℝ)-r| := by
  have h0 := abs_le.mp (window_abs (hs hi))
  have h1 : (n:ℝ)+1 ≤ radius n K := by
    unfold radius;linarith [show (2:ℝ) ≤ K by exact_mod_cast hk]
  have hl (l : ℕ) : ∀ r ∈ leftRoots v l, r ≤ -radius n K := by
    induction l with
    | zero => simp [leftRoots]
    | succ l ih =>
      intro r hr
      rw [left_step,List.mem_append,List.mem_replicate] at hr
      rcases hr with ⟨_,rfl⟩|hr
      · exact neg_le_neg (h.left.above _)
      exact ih _ hr
  have hr (l : ℕ) : ∀ r ∈ rightRoots u l, radius n K ≤ r := by
    induction l with
    | zero => simp [rightRoots]
    | succ l ih =>
      intro r hr
      rw [right_step,List.mem_append,List.mem_replicate] at hr
      rcases hr with hr|⟨_,rfl⟩
      · exact ih _ hr
      exact h.right.above _
  intro r hmem
  rw [truncation,List.mem_append,List.mem_append] at hmem
  rcases hmem with (ha|ha)|ha
  · linarith [hl k r ha,le_abs_self ((i:ℝ)-r)]
  · exact (selected_distance hs ht hk (T:=2*(radius n K+1)) (Y:=[]) (Z:=[])
      (by simp [OutsideLists]) (by linarith) hi (z:=r) (by simp [completeRoots,pairs,ha])).1
  · linarith [hr k r ha,neg_le_abs ((i:ℝ)-r)]

def partialLine (n K : ℕ) (S : Finset ℤ) (u v : ℕ → ℝ) (x : ℝ) (l : ℕ) :=
  innerPoly (rootsInside n K S) x *
    (∏ k ∈ range l, (1-x/odd u k)*(1+x/odd v k))^2

theorem normalize (n K : ℕ) (S : Finset ℤ) {A : ℝ} (h : Matched (odd u) (odd v) A)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, innerPoly (truncation n K S u v k) x =
      C * partialLine n K S u v x k := by
  induction k with
  | zero =>
    exact ⟨1,one_pos,by intro x;simp [truncation,leftRoots,rightRoots,partialLine]⟩
  | succ k ih =>
    obtain ⟨C,hC,hh⟩ := ih
    have hx := (h.pos k).1
    have hy := (h.pos k).2
    refine ⟨C*(odd u k*odd v k)^2,by positivity,?_⟩
    intro x
    have hm : innerPoly (truncation n K S u v (k+1)) x =
        (x- -odd v k)^2 * innerPoly (truncation n K S u v k) x * (x-odd u k)^2 := by
      simp only [truncation,left_step,right_step,inner_append]
      simp only [innerPoly,List.map_replicate,List.prod_replicate]
      ring
    rw [hm,hh,partialLine,partialLine,prod_range_succ]
    field_simp
    ring

theorem interval_ratio (hN : (16:ℝ) ≤ N) (hs : S ⊆ Pattern.win n) (ht : S.Nonempty)
    (hk : 2 ≤ K) {A : ℝ} (h : RayData N n K ρ S u v A)
    (hi : i ∈ S) (j : ℤ) (k : ℕ) :
    |partialLine n K S u v j k| ≤ |partialLine n K S u v i k| *
      exp ((∫ z in -v (2*k)..u (2*k), sigma N n K ρ S z * test (width N) j i z) +
        4*size (width N) j i) := by
  have h0 : 0 < (N:ℝ) := by linarith
  have hd : 0 < width N := by unfold width;positivity
  have hw : width N ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 2*N)).mpr (by linarith)
  have hab : -v (2*k) ≤ u (2*k) := by
    linarith [positive_radius n K,h.left.above (2*k),h.right.above (2*k)]
  obtain ⟨g,hg,hvar⟩ := test_var hd j i hab
  have he := (abs_le.mp ((h.discrepancy k).2 _ _ (test_cont hd j i) hg)).2
  have hh := list_test hd (truncation n K S u v k) j i
    (fun r hr => hw.trans (ray_distance h hs ht hk hi k r hr))
  obtain ⟨C,hC,hf⟩ := normalize n K S h.matched k
  rw [hf,hf,abs_mul,abs_mul,abs_of_pos hC,mul_assoc] at hh
  apply (le_of_mul_le_mul_left hh hC).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (abs_nonneg _)

theorem real_ratio (hN : (16:ℝ) ≤ N) (hn : n ≤ 2*N) (hK : K < N)
    (hm : density N ρ ∈ Set.Ioc (0:ℝ) 1) (hs : S ⊆ Pattern.win n)
    (ht : S.Nonempty) (hk : 2 ≤ K) {A : ℝ} (h : RayData N n K ρ S u v A)
    (hi : i ∈ S) (j : ℤ) :
    let V := potential (radius n K) (field N n K ρ S)
    let P := line (rootsInside n K S) (odd u) (odd v)
    P j ≤ P i * exp (V j - V i + 32 + 4*size (width N) j i) := by
  intro V P
  obtain ⟨D,hD,hlim⟩ := sigma_limit hN hn hK hm h.right h.left j i
  have hf (l : ℤ) : Tendsto (partialLine n K S u v l) atTop (𝓝 (P l)) :=
    partial_limit h.matched _ _
  have he := le_of_tendsto_of_tendsto ((hf j).abs)
    ((hf i).abs.mul (hlim.add_const (4*size (width N) j i)).rexp)
    (Eventually.of_forall (interval_ratio hN hs ht hk h hi j))
  rw [abs_of_nonneg (h.nn j),abs_of_nonneg (h.nn i)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (add_le_add hD le_rfl)) (h.nn i))
end Mimics.Rays
