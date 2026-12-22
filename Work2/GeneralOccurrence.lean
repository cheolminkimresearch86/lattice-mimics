module

public import Work2.PairMeasurability
public import Work2.FactorialExpectation

@[expose] public section

/-! Measurability of arbitrary-order factorial statistics for configurations
off the lattice. A canonical label has a position and a finite copy index.
Integrating a uniform average over copy indices against the counting measure
recovers the ordinary sum over the occurrence labels. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model
namespace Config
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_mult_at (X : Ω → Config) (hX : Measurable X) (p : Ω → ℝ) (hp : Measurable p) :
    Measurable (fun ω => (X ω).mult (p ω)) := by
  have h := measurable_random_lintegral X hX (f:= fun q : Ω × ℝ => if q.2 = p q.1 then (1:ℝ≥0∞) else 0)
    (measurable_const.ite (measurableSet_eq_fun measurable_snd (hp.comp measurable_fst)) measurable_const)
  have eq (ω : Ω) : (∫⁻ x, if x = p ω then (1:ℝ≥0∞) else 0 ∂(X ω).countingMeasure) =
      ((X ω).mult (p ω):ℝ≥0∞) := by
    classical
    rw [show (fun x : ℝ => if x = p ω then (1:ℝ≥0∞) else 0) =
      ({p ω}:Set ℝ).indicator (fun _ => (1:ℝ≥0∞)) from rfl,
      lintegral_indicator (measurableSet_singleton _)]
    simp [countingMeasure_apply _ (measurableSet_singleton _),count_singleton]
  simp_rw [eq] at h
  simpa using h.ennreal_toReal.nat_floor

abbrev Mark := ℝ × ℕ
abbrev mark (C : Config) (l : C.Label) : Mark := (l.1,l.2.val)

theorem measurable_label_sum (X : Ω → Config) (hX : Measurable X) {f : Ω × Mark → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun ω => ∑' l : (X ω).Label, f (ω,mark _ l)) := by
  classical
  let m := fun q : Ω × ℝ => (X q.1).mult q.2
  have hm : Measurable m := measurable_mult_at (X ∘ Prod.fst) (hX.comp measurable_fst) Prod.snd measurable_snd
  let g := fun q : Ω × ℝ => ∑' k : ℕ, if k < m q then f (q.1,q.2,k) else 0
  have hg : Measurable g := Measurable.tsum (fun k =>
    (hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).ite
      (measurableSet_lt measurable_const hm) measurable_const)
  have hcast : Measurable (fun q => (m q : ℝ≥0∞)) := (measurable_of_countable _).comp hm
  have H := measurable_random_lintegral X hX (hg.div hcast)
  convert H using 1
  funext ω
  rw [lintegral_countingMeasure, ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply tsum_congr
  intro x
  change (∑' i : Fin ((X ω).mult x), f (ω,x,i.val)) =
    ∑' _i : Fin ((X ω).mult x), g (ω,x) / ((X ω).mult x : ℝ≥0∞)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have eq : g (ω,x) = ∑ i : Fin ((X ω).mult x), f (ω,x,i.val) := by
    dsimp [g,m]
    rw [tsum_eq_sum (s:=Finset.range ((X ω).mult x)) (fun j hj => if_neg (by simpa using hj))]
    simpa only [Finset.mem_range, Finset.sum_dite_irrel, Finset.sum_ite_of_true] using
      (Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))).trans (Fin.sum_univ_eq_sum_range _ _).symm
  rw [eq]
  by_cases hz : (X ω).mult x = 0
  · simp [hz]
  · rw [mul_comm, ENNReal.div_mul_cancel (by exact_mod_cast hz) (by simp)]

theorem measurable_tuple_sum (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Config) (hX : Measurable X) {f : Ω × (Fin n → Mark) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun ω => ∑' l : Fin n → (X ω).Label,
      f (ω,fun i => mark _ (l i))) := by
  induction n generalizing Ω with
  | zero =>
    have eq (ω : Ω) : (∑' l : Fin 0 → (X ω).Label, f (ω,fun i => mark _ (l i))) =
        f (ω,Fin.elim0) := by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → (X ω).Label) (fun l hl => (hl (Subsingleton.elim _ _)).elim)]
      exact congrArg f (Prod.ext rfl (Subsingleton.elim _ _))
    simp_rw [eq]
    exact hf.comp (measurable_id.prodMk measurable_const)
  | succ n ih =>
    let g := fun q : (Ω × Mark) × (Fin n → Mark) => f (q.1.1, Fin.cons q.1.2 q.2)
    have hg : Measurable g := by
      apply hf.comp (measurable_fst.fst.prodMk (measurable_pi_iff.mpr ?_))
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst.snd
      · exact (measurable_pi_apply j).comp measurable_snd
    have hinner := ih (fun z : Ω × Mark => X z.1) (hX.comp measurable_fst) hg
    have hout := measurable_label_sum X hX hinner
    convert hout using 1
    funext ω
    let a := fun q : (X ω).Label × (Fin n → (X ω).Label) =>
      f (ω,Fin.cons (mark _ q.1) (fun i => mark _ (q.2 i)))
    change _ = ∑' u, ∑' v, a (u,v)
    rw [← ENNReal.tsum_prod' (f:=a)]
    exact ((Fin.consEquiv (fun _ : Fin (n+1) => (X ω).Label)).tsum_eq
      (fun l => f (ω,fun i => mark _ (l i)))).symm.trans (tsum_congr fun l => by
        congr 1
        refine Prod.ext ?_ ?_
        · rfl
        funext i
        exact Fin.cases rfl (fun j => rfl) i)

theorem mark_injective (C : Config) : Function.Injective (mark C) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  obtain ⟨rfl,hj⟩ := Prod.mk.inj he
  exact congrArg (Sigma.mk x) (Fin.ext hj)

theorem measurable_injective_sum {n : ℕ} (X : Ω → Config) (hX : Measurable X)
    {f : Coordinates n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun ω => ∑' l : Fin n ↪ (X ω).Label, f (fun i => (l i).1)) := by
  classical
  let g (s : Fin n → Mark) := if Function.Injective s then f (fun i => (s i).1) else 0
  have hinj : MeasurableSet {s : Fin n → Mark | Function.Injective s} := by
    change MeasurableSet {s : Fin n → Mark | ∀ i j, s i = s j → i = j}
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (isClosed_eq (continuous_apply i : Continuous (fun s : Fin n → Mark => s i)) (continuous_apply j)).measurableSet.compl
  have hg : Measurable g := (hf.comp (Measurable.of_eval fun i =>
    (measurable_pi_apply i).fst)).ite hinj measurable_const
  have h := measurable_tuple_sum n X hX (hg.comp measurable_snd)
  convert h using 1
  funext ω
  let A := (X ω).Label
  let e : (Fin n ↪ A) ≃ {t : Fin n → A // Function.Injective t} :=
    ⟨fun t => ⟨t,t.injective⟩,fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← e.symm.tsum_eq (fun l => f (fun i => (l i).1))]
  change (∑' l : {t : Fin n → A | Function.Injective t}, (fun v : Fin n → A => f (fun i => (v i).1)) l.val) = _
  rw [tsum_subtype {t : Fin n → A | Function.Injective t} (fun v => f (fun i => (v i).1))]
  apply tsum_congr
  intro l
  by_cases hh : Function.Injective l
  · have hi : Function.Injective (fun i => mark (X ω) (l i)) := (mark_injective _).comp hh
    simp [g,hh,hi,e,Set.indicator] 
  · have hn : ¬ Function.Injective (fun i => mark (X ω) (l i)) := fun hi => hh (fun _ _ h => hi (congrArg (mark _) h))
    simp [g,hh,hn,Set.indicator]

end Config

private theorem tsum_signed_parts {ι : Type*} (u : ι → ℝ) (hs : Summable u) :
    ((∑' i, ENNReal.ofReal (u i)).toReal - (∑' i, ENNReal.ofReal (-u i)).toReal) =
      ∑' i, u i := by
  let v := fun i => max (u i) 0
  let w := fun i => max (-u i) 0
  have hv (i) : 0 ≤ v i := le_max_right _ _
  have hw (i) : 0 ≤ w i := le_max_right _ _
  have hvs : Summable v := Summable.of_nonneg_of_le hv (fun i => max_le (le_abs_self _) (abs_nonneg _)) hs.abs
  have hws : Summable w := Summable.of_nonneg_of_le hw (fun i => max_le (neg_le_abs _) (abs_nonneg _)) hs.abs
  have ep (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
    rcases le_total x 0 with h|h <;> simp [*,ENNReal.ofReal_of_nonpos]
  rw [show (∑' i, ENNReal.ofReal (u i)) = ENNReal.ofReal (∑' i, v i) by
        simpa [v,ep] using (ENNReal.ofReal_tsum_of_nonneg hv hvs).symm,
      show (∑' i, ENNReal.ofReal (-u i)) = ENNReal.ofReal (∑' i, w i) by
        simpa [w,ep] using (ENNReal.ofReal_tsum_of_nonneg hw hws).symm,
      ENNReal.toReal_ofReal (tsum_nonneg hv), ENNReal.toReal_ofReal (tsum_nonneg hw), ← hvs.tsum_sub hws]
  exact tsum_congr fun i => by dsimp [v,w]; rcases le_total (u i) 0 with h|h <;> simp [*,neg_nonneg,neg_nonpos]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem aeStronglyMeasurable_factorial_general (hX : Measurable X) (hu : UnitIntensity P X)
    {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    AEStronglyMeasurable (fun ω => (X ω).factorialSum F) P := by
  let A (f : Coordinates n → ℝ) (ω : Ω) := (∑' l : Fin n ↪ (X ω).Label,
    ENNReal.ofReal (f (fun i => (l i).1))).toReal
  let D (f : Coordinates n → ℝ) := fun ω => A f ω - A (fun x => -f x) ω
  have hD (f : Coordinates n → ℝ) (hm : Measurable f) : Measurable (D f) :=
    (Config.measurable_injective_sum X hX (ENNReal.measurable_ofReal.comp hm)).ennreal_toReal.sub
      (Config.measurable_injective_sum X hX (ENNReal.measurable_ofReal.comp hm.neg)).ennreal_toReal
  let R := D (fun x => (F x).re)
  let I := D (fun x => (F x).im)
  have hm : Measurable (fun ω => (R ω : ℂ) + (I ω : ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (hD _ (Complex.continuous_re.measurable.comp F.continuous.measurable))).add
      ((Complex.continuous_ofReal.measurable.comp (hD _ (Complex.continuous_im.measurable.comp F.continuous.measurable))).mul_const _)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_summable_factorials hX hu] with ω hω
  let a := fun l : Fin n ↪ (X ω).Label => F (fun i => (l i).1)
  have ha : Summable a := hω n F
  have hR : R ω = (∑' l, a l).re := (tsum_signed_parts (fun l => (a l).re)
    (Complex.reCLM.hasSum ha.hasSum).summable).trans (Complex.re_tsum ha).symm
  have hI : I ω = (∑' l, a l).im := (tsum_signed_parts (fun l => (a l).im)
    (Complex.imCLM.hasSum ha.hasSum).summable).trans (Complex.im_tsum ha).symm
  rw [hR,hI,Complex.re_add_im]
  rfl

theorem integrable_factorial_general (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) {n : ℕ} (hn : 0 < n) (hm : LocalMoment P X n)
    (F : SchwartzMap (Coordinates n) ℂ) : Integrable (fun ω => (X ω).factorialSum F) P :=
  ⟨aeStronglyMeasurable_factorial_general hX hu F, hasFiniteIntegral_factorial hX hs hu hn hm F⟩

#print axioms aeStronglyMeasurable_factorial_general
#print axioms integrable_factorial_general
end Work2.Model
