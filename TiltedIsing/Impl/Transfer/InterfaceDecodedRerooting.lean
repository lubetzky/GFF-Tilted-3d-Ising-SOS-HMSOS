-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePhysicalHistoryRerooting

/-! # Rerooting by the decoded integer preserves local convergence of the histories

Lemma 6.15 [`lem:physical-reconstruction`] ("a further vertical rerooting
by a decoded integer preserves local convergence"), the proof of Lemma 6.15 [`lem:physical-reconstruction`] (the proof restricts the integer
to `[-L, L]` and lets `L → ∞`) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`] (the original interface rooting is
recovered by rerooting with the decoded integer `S(0)`).

The rerooting by the decoded integer is the map `interfaceHistoryRerootBySorting`, which rerooting
all four fields of a history vertically by `S(0) = columnHeight h.sorting (0,0)`.  A cylinder event
of the rerooted history is the disjoint union over `m = S(0)` of the events `{S(0) = m}` intersected
with a cylinder event of the shifted window; the clause `InterfaceDecodedIntegerJointConvergence`
gives the convergence of each term, and its tightness clause controls the tail.  This is a pure
measure-theoretic argument and uses no property of the finite-volume laws.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped ENNReal

/-- Rerooting of a history by its decoded integer `S(0)`: all four fields are vertically rerooted by
`columnHeight h.sorting (0,0)` (the common rerooting of Lemma 6.15 [`lem:physical-reconstruction`]). -/
noncomputable def interfaceHistoryRerootBySorting (h : InterfacePhysicalHistory) :
    InterfacePhysicalHistory :=
  let k := TiltedIsing.columnHeight h.sorting (0, 0)
  ⟨interfaceHistoryRerootField k h.interface, interfaceHistoryRerootField k h.sorting,
    interfaceHistoryRerootField k h.middle, interfaceHistoryRerootField k h.reference⟩

theorem measurable_interfaceHistoryRerootBySorting :
    Measurable interfaceHistoryRerootBySorting := by
  have hk : Measurable (fun h : InterfacePhysicalHistory =>
      TiltedIsing.columnHeight h.sorting (0, 0)) :=
    (measurable_columnHeight_cube (0, 0)).comp measurable_interfacePhysicalHistory_sorting
  have key : ∀ {g : InterfacePhysicalHistory → Cube → Bool}, Measurable g →
      Measurable (fun h : InterfacePhysicalHistory =>
        interfaceHistoryRerootField (TiltedIsing.columnHeight h.sorting (0, 0)) (g h)) := by
    intro g hg
    exact measurable_interfaceHistoryRerootField.comp (hk.prodMk hg)
  exact measurable_interfacePhysicalHistory_mk
    (key measurable_interfacePhysicalHistory_interface)
    (key measurable_interfacePhysicalHistory_sorting)
    (key measurable_interfacePhysicalHistory_middle)
    (key measurable_interfacePhysicalHistory_reference)

/-- The window of the vertically shifted cylinder: `A` moved up by `m`. -/
def interfaceRerootWindow (m : ℤ) (A : Finset Cube) : Finset Cube :=
  A.image fun c => (c.1, c.2.1, c.2.2 + m)

/-- The pattern of the vertically shifted cylinder. -/
def interfaceRerootPattern (m : ℤ) (η : Cube → Bool × Bool × Bool × Bool) :
    Cube → Bool × Bool × Bool × Bool :=
  fun d => η (d.1, d.2.1, d.2.2 - m)

/-- On the event `S(0) = m`, the preimage of a cylinder under the rerooting by the decoded integer is
the cylinder of the shifted window. -/
theorem interfaceRerootBySorting_preimage_inter (A : Finset Cube)
    (η : Cube → Bool × Bool × Bool × Bool) (m : ℤ) :
    interfaceHistoryRerootBySorting ⁻¹' interfacePhysicalHistoryCylinder A η ∩
        {h | TiltedIsing.columnHeight h.sorting (0, 0) = m} =
      {h | TiltedIsing.columnHeight h.sorting (0, 0) = m} ∩
        interfacePhysicalHistoryCylinder (interfaceRerootWindow m A) (interfaceRerootPattern m η) := by
  ext h
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    interfacePhysicalHistoryCylinder, interfaceRerootWindow, interfaceRerootPattern,
    Finset.mem_image, forall_exists_index, and_imp, interfaceHistoryRerootBySorting]
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨hm, ?_⟩
    rintro d c hcA rfl
    subst hm
    simpa [interfaceHistoryRerootField] using hc c hcA
  · rintro ⟨hm, hc⟩
    refine ⟨?_, hm⟩
    intro c hcA
    subst hm
    simpa [interfaceHistoryRerootField] using hc _ c hcA rfl

/-- The decoded integer at the origin column. -/
noncomputable def interfaceDecodedOrigin (h : InterfacePhysicalHistory) : ℤ :=
  TiltedIsing.columnHeight h.sorting (0, 0)

theorem measurable_interfaceDecodedOrigin : Measurable interfaceDecodedOrigin :=
  (measurable_columnHeight_cube (0, 0)).comp measurable_interfacePhysicalHistory_sorting

theorem measurableSet_interfaceDecodedOrigin_eq (m : ℤ) :
    MeasurableSet {h : InterfacePhysicalHistory | interfaceDecodedOrigin h = m} :=
  measurable_interfaceDecodedOrigin (measurableSet_singleton m)

theorem measurableSet_interfaceDecodedOrigin_gt (K : ℕ) :
    MeasurableSet {h : InterfacePhysicalHistory | (K : ℤ) < |interfaceDecodedOrigin h|} :=
  (measurable_interfaceDecodedOrigin.abs) measurableSet_Ioi

/-- Splitting an event according to the decoded integer: the mass of `F` is the sum over
`|S(0)| ≤ K` plus the part of `F` on `|S(0)| > K`. -/
theorem interfaceDecodedOrigin_split (ν : Measure InterfacePhysicalHistory) [IsFiniteMeasure ν]
    (F : Set InterfacePhysicalHistory) (hF : MeasurableSet F) (K : ℕ) :
    ν.real F = ∑ m ∈ Finset.Icc (-(K : ℤ)) K, ν.real (F ∩ {h | interfaceDecodedOrigin h = m}) +
      ν.real (F ∩ {h | (K : ℤ) < |interfaceDecodedOrigin h|}) := by
  have hB : {h : InterfacePhysicalHistory | |interfaceDecodedOrigin h| ≤ K} =
      ⋃ m ∈ Finset.Icc (-(K : ℤ)) K, {h | interfaceDecodedOrigin h = m} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · intro hh
      exact ⟨interfaceDecodedOrigin h, abs_le.mp hh, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact abs_le.mpr hm
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc (-(K : ℤ)) K))
      (fun m : ℤ => F ∩ {h | interfaceDecodedOrigin h = m}) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr ?_
    rintro h ⟨_, ha⟩ ⟨_, hb⟩
    exact hab (ha.symm.trans hb)
  have hsum : ν.real (F ∩ {h | |interfaceDecodedOrigin h| ≤ K}) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, ν.real (F ∩ {h | interfaceDecodedOrigin h = m}) := by
    rw [hB, Set.inter_iUnion₂]
    exact measureReal_biUnion_finset hdisj (fun m _ => hF.inter
      (measurableSet_interfaceDecodedOrigin_eq m))
  have hBm : MeasurableSet {h : InterfacePhysicalHistory | |interfaceDecodedOrigin h| ≤ K} :=
    (measurable_interfaceDecodedOrigin.abs) measurableSet_Iic
  have hdiff : F ∩ {h | (K : ℤ) < |interfaceDecodedOrigin h|} =
      F \ {h | |interfaceDecodedOrigin h| ≤ K} := by
    ext h
    simp [Set.mem_sdiff, not_le]
  rw [← hsum, hdiff, measureReal_inter_add_sdiff hBm]

/-- The tail bound of the decoding: the part of an event on `|S(0)| > K` is at most the tail. -/
theorem interfaceDecodedOrigin_tail_le (ν : Measure InterfacePhysicalHistory) [IsFiniteMeasure ν]
    (F : Set InterfacePhysicalHistory) (K : ℕ) :
    ν.real (F ∩ {h | (K : ℤ) < |interfaceDecodedOrigin h|}) ≤
      ν.real {h | (K : ℤ) < |interfaceDecodedOrigin h|} :=
  measureReal_mono Set.inter_subset_right

/-- Local convergence to a probability law forces the zero-or-probability laws to be probability
laws eventually: the empty cylinder is the whole space. -/
theorem interfacePhysicalHistoryConvergesLocally_eventually_prob
    (Q : ℕ+ → Measure InterfacePhysicalHistory) [∀ n, IsZeroOrProbabilityMeasure (Q n)]
    (μ : Measure InterfacePhysicalHistory) [IsProbabilityMeasure μ]
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (Q n) := by
  have h := hloc ∅ (fun _ => (false, false, false, false))
  have huniv : interfacePhysicalHistoryCylinder ∅ (fun _ => (false, false, false, false)) =
      Set.univ := by
    ext h
    simp [interfacePhysicalHistoryCylinder]
  simp only [huniv, measure_univ] at h
  have hev : ∀ᶠ n in atTop, Q n Set.univ ≠ 0 :=
    h.eventually_ne one_ne_zero
  filter_upwards [hev] with n hn
  rcases (inferInstance : IsZeroOrProbabilityMeasure (Q n)).measure_univ with h0 | h1
  · exact absurd h0 hn
  · exact ⟨h1⟩

/-- Rerooting by the decoded integer preserves local convergence of the histories
(Lemma 6.15 [`lem:physical-reconstruction`], with the proof of Lemma 6.15 [`lem:physical-reconstruction`]).  The
hypotheses are the local convergence of the `φ(0)=0`-rooted histories (finite-volume laws that are
zero or probability measures, which every Gibbs law is, to a probability law) and the joint
convergence of the decoded integer `S(0)` (`InterfaceDecodedIntegerJointConvergence`, convergence
on each cylinder jointly with `S(x) = k`, and tightness of `S(x)`); the conclusion is the local
convergence of the histories rerooted by `S(0)`. -/
theorem interfaceRerootBySorting_convergesLocally
    (Q : ℕ+ → Measure InterfacePhysicalHistory) [hQ : ∀ n, IsZeroOrProbabilityMeasure (Q n)]
    (μ : Measure InterfacePhysicalHistory) [hμ : IsProbabilityMeasure μ]
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hint : InterfaceDecodedIntegerJointConvergence Q μ) :
    InterfacePhysicalHistoryConvergesLocally
      (fun n => (Q n).map interfaceHistoryRerootBySorting)
      (μ.map interfaceHistoryRerootBySorting) := by
  have hfin := interfacePhysicalHistoryConvergesLocally_eventually_prob Q μ hloc
  intro A η
  have hE : MeasurableSet (interfaceHistoryRerootBySorting ⁻¹' interfacePhysicalHistoryCylinder A η) :=
    measurable_interfaceHistoryRerootBySorting (measurableSet_interfacePhysicalHistoryCylinder A η)
  rw [Measure.map_apply measurable_interfaceHistoryRerootBySorting
    (measurableSet_interfacePhysicalHistoryCylinder A η)]
  simp_rw [Measure.map_apply measurable_interfaceHistoryRerootBySorting
    (measurableSet_interfacePhysicalHistoryCylinder A η)]
  set E := interfaceHistoryRerootBySorting ⁻¹' interfacePhysicalHistoryCylinder A η with hEdef
  -- the real-valued statement
  suffices hreal : Tendsto (fun n => (Q n).real E) atTop (𝓝 (μ.real E)) by
    exact (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hcyl : ∀ (ν : Measure InterfacePhysicalHistory) (m : ℤ),
      E ∩ {h | interfaceDecodedOrigin h = m} =
        {h | TiltedIsing.columnHeight h.sorting (0, 0) = m} ∩
          interfacePhysicalHistoryCylinder (interfaceRerootWindow m A)
            (interfaceRerootPattern m η) := fun ν m =>
    interfaceRerootBySorting_preimage_inter A η m
  -- convergence of each term of the finite sum
  have hterm : ∀ m : ℤ, Tendsto (fun n => (Q n).real (E ∩ {h | interfaceDecodedOrigin h = m}))
      atTop (𝓝 (μ.real (E ∩ {h | interfaceDecodedOrigin h = m}))) := by
    intro m
    rw [hcyl μ m]
    exact hint.1 (0, 0) m (interfaceRerootWindow m A) (interfaceRerootPattern m η)
  have hterm0 : ∀ m : ℤ, Tendsto
      (fun n => (Q n).real ({h : InterfacePhysicalHistory | interfaceDecodedOrigin h = m}))
      atTop (𝓝 (μ.real ({h : InterfacePhysicalHistory | interfaceDecodedOrigin h = m}))) := by
    intro m
    have h := hint.1 (0, 0) m ∅ (fun _ => (false, false, false, false))
    have huniv : interfacePhysicalHistoryCylinder ∅ (fun _ => (false, false, false, false)) =
        Set.univ := by
      ext h
      simp [interfacePhysicalHistoryCylinder]
    simpa [huniv, interfaceDecodedOrigin] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK0⟩ := hint.2 (0, 0) (ε / 4) (by positivity)
  have hK : ∀ᶠ n in atTop,
      (Q n).real {h : InterfacePhysicalHistory | (K : ℤ) < |interfaceDecodedOrigin h|} < ε / 4 :=
    hK0
  -- limit side tail
  have hμtail : μ.real {h | (K : ℤ) < |interfaceDecodedOrigin h|} ≤ ε / 4 := by
    have hsplit : ∀ (ν : Measure InterfacePhysicalHistory) [IsProbabilityMeasure ν],
        ν.real {h : InterfacePhysicalHistory | (K : ℤ) < |interfaceDecodedOrigin h|} =
          1 - ∑ m ∈ Finset.Icc (-(K : ℤ)) K, ν.real {h | interfaceDecodedOrigin h = m} := by
      intro ν _
      have := interfaceDecodedOrigin_split ν Set.univ MeasurableSet.univ K
      simp only [Set.univ_inter, probReal_univ] at this
      linarith
    have hlim : Tendsto (fun n => ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        (Q n).real {h : InterfacePhysicalHistory | interfaceDecodedOrigin h = m}) atTop
        (𝓝 (∑ m ∈ Finset.Icc (-(K : ℤ)) K,
          μ.real {h : InterfacePhysicalHistory | interfaceDecodedOrigin h = m})) :=
      tendsto_finset_sum _ fun m _ => hterm0 m
    have hge : 1 - ε / 4 ≤ ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        μ.real {h : InterfacePhysicalHistory | interfaceDecodedOrigin h = m} := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hK, hfin] with n hn hnp
      have := @hsplit (Q n) hnp
      linarith
    have := hsplit μ
    linarith
  have hfin : Tendsto (fun n => ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      (Q n).real (E ∩ {h | interfaceDecodedOrigin h = m})) atTop
      (𝓝 (∑ m ∈ Finset.Icc (-(K : ℤ)) K, μ.real (E ∩ {h | interfaceDecodedOrigin h = m}))) :=
    tendsto_finset_sum _ fun m _ => hterm m
  have hfin' := (Metric.tendsto_atTop.mp hfin) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := hfin'
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hK
  refine ⟨max N N2, fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at h1 ⊢
  have hsQ := interfaceDecodedOrigin_split (Q n) E hE K
  have hsμ := interfaceDecodedOrigin_split μ E hE K
  have tQ0 : 0 ≤ (Q n).real (E ∩ {h | (K : ℤ) < |interfaceDecodedOrigin h|}) := measureReal_nonneg
  have tμ0 : 0 ≤ μ.real (E ∩ {h | (K : ℤ) < |interfaceDecodedOrigin h|}) := measureReal_nonneg
  have tQ1 := interfaceDecodedOrigin_tail_le (Q n) E K
  have tμ1 := interfaceDecodedOrigin_tail_le μ E K
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ## The finite-volume identity: the `S(0)=0`-rooted law is the rerooting of the `φ(0)=0`-rooted law -/

/-- A graph column has vertical ends. -/
theorem hasEnds_graphColumn (h : ℤ) : HasEnds (fun z : ℤ => decide (z < h)) :=
  ⟨⟨h, fun z hz => by simpa using hz⟩, ⟨h, fun z hz => by simpa using hz⟩⟩

/-- Vertical rerooting by `k` lowers the height of a column with vertical ends by `k`. -/
theorem columnHeight_interfaceHistoryRerootField (k : ℤ) (f : Cube → Bool) (x : ℤ × ℤ)
    (hends : HasEnds (fun z => f (x.1, x.2, z))) :
    TiltedIsing.columnHeight (interfaceHistoryRerootField k f) x =
      TiltedIsing.columnHeight f x - k := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  have hs := charge_shift (fun z => f (x.1, x.2, z)) hends (-k)
  have hcol : fiber 2 (interfaceHistoryRerootField k f) (x.1, x.2, 0) =
      fun z => f (x.1, x.2, z - -k) := by
    funext z
    simp [fiber, setCubeCoord, interfaceHistoryRerootField]
  rw [hcol, hs]
  have : charge (fun z => f (x.1, x.2, z)) = charge (fiber 2 f (x.1, x.2, 0)) := by
    congr 1
  rw [this]
  ring

/-- Rerooting by `k` and then by `-k` is the identity. -/
theorem interfaceHistoryRerootField_neg (k : ℤ) (f : Cube → Bool) :
    interfaceHistoryRerootField (-k) (interfaceHistoryRerootField k f) = f := by
  funext c
  simp [interfaceHistoryRerootField]

/-- The translation by `0` is the identity. -/
theorem interfaceHistoryTranslateField_zero (f : Cube → Bool) :
    interfaceHistoryTranslateField 0 f = f := by
  funext c
  simp [interfaceHistoryTranslateField]

/-- On the history of a root (`S(0) = 0`), the rerooting by the decoded integer undoes the common
rerooting by `φ(0)`: `reroot_{S(0)} ∘ shift_0 = id` (Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceRerootBySorting_shift_zero_historyOfRoot {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    interfaceHistoryRerootBySorting
        (interfacePhysicalHistoryShift 0 (interfacePhysicalHistoryOfRoot I)) =
      interfacePhysicalHistoryOfRoot I := by
  obtain ⟨N, hN, _⟩ := I.1.2
  have hends2 : HasFiberEnds 2 I.1.1 := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N I.1.1 hN 2
  have hS0 : TiltedIsing.columnHeight (tetris 2 I.1.1) (0, 0) = 0 := by
    rw [← physicalInterfaceRootHeight_eq_thirdStage]
    exact I.2
  have hgraph := tetris_vertical_graph I.1.1 hends2
  set k : ℤ := TiltedIsing.columnHeight (interfacePhysicalHistoryOfRoot I).reference
    (0 : ℤ × ℤ) with hk
  have hends : HasEnds (fun z => (interfaceHistoryTranslateField (0 : ℤ × ℤ)
      (interfacePhysicalHistoryOfRoot I).sorting) ((0 : ℤ × ℤ).1, (0 : ℤ × ℤ).2, z)) := by
    have : (fun z => (interfaceHistoryTranslateField (0 : ℤ × ℤ)
        (interfacePhysicalHistoryOfRoot I).sorting) ((0 : ℤ × ℤ).1, (0 : ℤ × ℤ).2, z)) =
        fun z : ℤ => decide (z < TiltedIsing.columnHeight (tetris 2 I.1.1) (0, 0)) := by
      funext z
      simpa [interfaceHistoryTranslateField, interfacePhysicalHistoryOfRoot] using hgraph (0, 0) z
    rw [this]
    exact hasEnds_graphColumn _
  have hSk : TiltedIsing.columnHeight
      (interfaceHistoryRerootField k (interfaceHistoryTranslateField 0
        (interfacePhysicalHistoryOfRoot I).sorting)) (0, 0) = -k := by
    rw [columnHeight_interfaceHistoryRerootField k _ (0, 0) hends]
    have : TiltedIsing.columnHeight (interfaceHistoryTranslateField 0
        (interfacePhysicalHistoryOfRoot I).sorting) (0, 0) = 0 := by
      rw [columnHeight_translateField_origin]
      exact hS0
    rw [this]
    ring
  simp only [interfaceHistoryRerootBySorting, interfacePhysicalHistoryShift]
  rw [← hk, hSk]
  simp only [interfaceHistoryRerootField_neg, interfaceHistoryTranslateField_zero]

/-- The law of the observable under the Gibbs measure is the pushforward of the Gibbs law along
a measurable map of the observable. -/
theorem gibbsLaw_map_of_measurable {α γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (S : Set α) (E : α → ℝ) (obs : α → γ) (β : ℝ) {g : γ → δ} (hg : Measurable g) :
    (TiltedIsing.gibbsLaw S E obs β).map g = TiltedIsing.gibbsLaw S E (g ∘ obs) β := by
  unfold TiltedIsing.gibbsLaw
  rw [Measure.map_smul _ (hg.aemeasurable), Measure.map_sum hg.aemeasurable]
  congr 1
  refine congrArg Measure.sum (funext fun a => ?_)
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg]
  rfl

/-- The Gibbs law depends on the observable only through its values on the configuration set. -/
theorem gibbsLaw_congr_obs {α γ : Type*} [MeasurableSpace γ]
    (S : Set α) (E : α → ℝ) {obs obs' : α → γ} (β : ℝ) (h : ∀ a ∈ S, obs a = obs' a) :
    TiltedIsing.gibbsLaw S E obs β = TiltedIsing.gibbsLaw S E obs' β := by
  unfold TiltedIsing.gibbsLaw
  congr 2
  refine funext fun a => ?_
  rw [h a.1 a.2]

/-- A Gibbs law is a probability measure or the zero measure. -/
theorem gibbsLaw_isZeroOrProbabilityMeasure {α γ : Type*} [MeasurableSpace γ]
    (S : Set α) (E : α → ℝ) (obs : α → γ) (β : ℝ) :
    IsZeroOrProbabilityMeasure (TiltedIsing.gibbsLaw S E obs β) := by
  let w : S → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (-β * E a))
  let Z : ℝ≥0∞ := ∑' a : S, w a
  have hunfold : TiltedIsing.gibbsLaw S E obs β =
      Z⁻¹ • Measure.sum (fun a : S => w a • Measure.dirac (obs a)) := rfl
  by_cases hZtop : Z = ⊤
  · rw [hunfold, hZtop, ENNReal.inv_top, zero_smul]
    exact ⟨Or.inl (by simp)⟩
  by_cases hZzero : Z = 0
  · have hterms : ∀ a : S, w a = 0 := ENNReal.tsum_eq_zero.mp (by simpa [Z] using hZzero)
    have hsum : Measure.sum (fun a : S => w a • Measure.dirac (obs a)) = 0 := by
      have : (fun a : S => w a • (Measure.dirac (obs a) : Measure γ)) = fun _ => 0 := by
        funext a
        rw [hterms a, zero_smul]
      rw [this]
      exact Measure.sum_zero
    rw [hunfold, hsum, smul_zero]
    exact ⟨Or.inl (by simp)⟩
  · refine ⟨Or.inr ?_⟩
    rw [hunfold]
    change Z⁻¹ * (Measure.sum (fun a : S => w a • Measure.dirac (obs a))) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    change Z⁻¹ * Z = 1
    exact ENNReal.inv_mul_cancel hZzero hZtop

/-- The unbounded Gibbs law of the histories of roots is invariant under the common rerooting by
`φ(0)` followed by the rerooting by the decoded integer. -/
theorem gibbsLaw_historyOfRoot_reroot {n Θ₁ Θ₂ : ℕ+}
    (E : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ) (β : ℝ) :
    (TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂)) E
        interfacePhysicalHistoryOfRoot β).map
      (interfaceHistoryRerootBySorting ∘ interfacePhysicalHistoryShift 0) =
      TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂)) E
        interfacePhysicalHistoryOfRoot β := by
  rw [gibbsLaw_map_of_measurable _ _ _ _
    (measurable_interfaceHistoryRerootBySorting.comp (measurable_interfacePhysicalHistoryShift 0))]
  exact gibbsLaw_congr_obs _ _ β fun I _ =>
    interfaceRerootBySorting_shift_zero_historyOfRoot I

/-- The `S(0)=0`-rooted finite-volume history laws are the rerootings, by the decoded integer
`S(0)`, of the `φ(0)=0`-rooted finite-volume history laws (Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the original interface rooting is recovered by rerooting with `S(0)`). -/
theorem interfacePhysicalHistoryLawSequence_eq_reroot {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) :
    interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n =
      (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n).map
        interfaceHistoryRerootBySorting := by
  unfold interfaceReferenceRootedHistoryLawSequence
  rw [Measure.map_map measurable_interfaceHistoryRerootBySorting
    (measurable_interfacePhysicalHistoryShift 0)]
  unfold interfacePhysicalHistoryLawSequence
  split_ifs with hn
  · exact (gibbsLaw_historyOfRoot_reroot _ β).symm
  · exact (gibbsLaw_historyOfRoot_reroot _ β).symm

/-- Every finite-volume history law of the sequences is zero or a probability measure. -/
theorem interfacePhysicalHistoryLawSequence_isZeroOrProbability {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) :
    IsZeroOrProbabilityMeasure (interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n) := by
  unfold interfacePhysicalHistoryLawSequence
  split_ifs with hn
  · exact gibbsLaw_isZeroOrProbabilityMeasure _ _ _ _
  · exact gibbsLaw_isZeroOrProbabilityMeasure _ _ _ _

end TiltedIsing.Impl.Transfer

end
