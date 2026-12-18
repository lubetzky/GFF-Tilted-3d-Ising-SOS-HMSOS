-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryCarriers
public import TiltedIsing.Impl.Interface.ReplacementPatchHistorySum
public import TiltedIsing.Impl.Interface.HistoryVerticalCutoff
public import TiltedIsing.Impl.Interface.ColumnDisplacement
public import TiltedIsing.Impl.Sos.FiberPressureTVLimit
public import TiltedIsing.Impl.Sos.FiberConditioning

/-! # Complete interface history positive budget statement

The source display eq. (3.26) [`eq:interface-positive-budget`],
with the absolute exponential rate quantified uniformly over monotone references. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge Filter Topology
open scoped ENNReal

/-- The explicit exponentially decaying rate used for the uniform-in-reference form of
`eq:interface-positive-budget`. -/
noncomputable def interfacePositiveBudgetRate (C t : ℝ) : ℝ :=
  C * Real.exp (-t / 64)

/-- The full finite physical reference patch, represented by all its oriented face orbits.
Proposition 3.25 [`prop:interface-positive-budget`]. -/
noncomputable def interfacePositiveBudgetReferencePatch
    (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  (interfaceQuotientFaces_finite_area n Θ₁ Θ₂ (Classical.choose φ.2) φ.1
    (Classical.choose_spec φ.2)).1.toFinset

/-- The quotient-face finset is the full physical reference patch. -/
theorem interfacePositiveBudgetReferencePatch_coe
    (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Set _) =
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  classical
  ext q
  simp [interfacePositiveBudgetReferencePatch]

/-- Finite collections of nonempty interface component footprints in `φ` whose projected
triangle supports are pairwise disjoint, as in the hard-core expansion at Proposition 3.25 [`prop:interface-positive-budget`]. -/
abbrev InterfacePositiveBudgetFootprintFamilies
    (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂) :=
  {Ps : Finset (Set OrientedReferenceFace) //
    (∀ P ∈ Ps, P.Nonempty ∧ P ⊆ orientedReferenceFaces φ.1) ∧
    (∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q →
      Disjoint (projectedFootprintTriangleSupport P)
        (projectedFootprintTriangleSupport Q))}

/-- The hard-core component sum on the final reference surface, with the actual single-component
coefficients `c_t^I(P)` from Proposition 3.25 [`prop:interface-positive-budget`]. -/
noncomputable def interfacePositiveBudgetHardCoreComponentSum
    (n Θ₁ Θ₂ : ℕ+) (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) : ℝ≥0∞ :=
  ∑' Ps : InterfacePositiveBudgetFootprintFamilies n Θ₁ Θ₂ φ,
    ∏ P ∈ Ps.1,
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).2 P

/-! The component coefficients and the full fiber use actual complete histories. Each state has
its own existential slab witness; no single cylinder cutoff is chosen for this carrier. -/

/-- The unbounded complete-history fiber over the final reference. The footprint condition records
that each assigned component belongs to the physical reference plaquettes. Members are actual
three-stage histories with independent existential slab witnesses
(the proof of Lemma 3.24 [`lem:interface-components`]; Proposition 3.25 [`prop:interface-positive-budget`]). -/
abbrev InterfacePositiveBudgetUnboundedHistoryFiber
    (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) :=
  InterfaceCompleteHistoriesIn (φ := φ) (hφ := hφ)
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)

/-- The unchanged reference is the empty actual three-stage history. -/
noncomputable def interfacePositiveBudgetEmptyHistory
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ := by
  classical
  let L := TiltedIsing.Impl.Sos.sosExpansionEmptyHistory φ hφ
  let M := Classical.choose φ.2
  have hLM : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [L, TiltedIsing.Impl.Sos.sosExpansionEmptyHistory] using
      Classical.choose_spec φ.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M L.finalSurface hLM 2
  have hfixed : tetris 2 L.finalSurface = L.finalSurface :=
    tetris_eq_self_of_antitone 2 L.finalSurface hends L.finalSos
  exact {
    lower := L
    verticalDefects := ∅
    verticalNonempty := by simp
    verticalSeparated := by
      intro d hd e he hne q hq r hr
      simp at hd
    interface := L.finalSurface
    interfaceAdmissible := ⟨M, hLM,
      TiltedIsing.Impl.Sos.axisAntitoneIn2_isBubbleFree n Θ₁ Θ₂ M
        L.finalSurface L.finalSos⟩
    interfaceIsPatch := by
      funext c
      simp [combineAxisDefectFamily]
    verticalTetris := hfixed
  }

/-- The unchanged reference history has zero three-stage excess. -/
theorem interfacePositiveBudgetEmptyHistory_excess
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) :
    (interfacePositiveBudgetEmptyHistory φ hφ).excess = 0 := by
  simp [interfacePositiveBudgetEmptyHistory, CompleteInterfaceHistory.excess,
    TiltedIsing.Impl.Sos.sosExpansionEmptyHistory, twoStepHistory.excess]

/-- Every complete history has all assigned footprints in the physical reference patch. -/
theorem interfacePositiveBudget_historyFootprintsInReference
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    X.FootprintsIn (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Set _) := by
  intro C q hq
  rcases hq with ⟨r, hr, rfl⟩
  have hrφ : r ∈ orientedReferenceFaces φ.1 :=
    interfaceBaseFootprintComponents_subset X.lower X.verticalDefects C hr
  have hface : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := ⟨r, hrφ, rfl⟩
  have hfinite := interfaceQuotientFaces_finite_area n Θ₁ Θ₂
    (Classical.choose φ.2) φ.1 (Classical.choose_spec φ.2)
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
    hfinite.1.toFinset
  exact hfinite.1.mem_toFinset.mpr hface

/-- Full unbounded interface fiber partition sum over complete histories, with no fixed-cylinder
cutoff. -/
noncomputable def interfacePositiveBudgetFullFiberZ
    (n Θ₁ Θ₂ : ℕ+) (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) : ℝ≥0∞ :=
  ∑' X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ,
    ENNReal.ofReal (Real.exp (-t * X.1.excess))

/-- The three inverse-step cutoff event on one actual unbounded complete history. -/
def interfacePositiveBudgetHistoryCutoff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (J : ℕ)
    (X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ) : Prop :=
  TiltedIsing.Impl.Sos.sosFiberCutoff J X.1.lower ∧
    FiberTruncation (fun z => TiltedIsing.columnHeight X.1.lower.finalSurface z)
      J (column X.1.interface)

/-- Real Boltzmann weight on one unbounded history when it obeys the J cutoffs. -/
noncomputable def interfacePositiveBudgetCutoffWeight
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (J : ℕ) (t : ℝ)
    (X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ) : ℝ := by
  classical
  exact if interfacePositiveBudgetHistoryCutoff J X then
    Real.exp (-t * X.1.excess) else 0

/-- Normalizing constant for the J-restricted law on the unbounded history fiber. -/
noncomputable def interfacePositiveBudgetCutoffNormalizer
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (J : ℕ) (t : ℝ) : ℝ :=
  TiltedIsing.Impl.Sos.fiberRestrictedPartition
    (fun X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ =>
      Real.exp (-t * X.1.excess)) (interfacePositiveBudgetHistoryCutoff J)

/-- Normalized cutoff mass on the full unbounded three-stage history fiber. -/
noncomputable def interfacePositiveBudgetCutoffMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (J : ℕ) (t : ℝ)
    (X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ) : ℝ :=
  TiltedIsing.Impl.Sos.fiberRestrictedMass
    (fun Y : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ =>
      Real.exp (-t * Y.1.excess)) (interfacePositiveBudgetHistoryCutoff J) X

/-- Total variation between the normalized J-cutoff law and the unbounded interface law. -/
noncomputable def interfacePositiveBudgetCutoffTV
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (J : ℕ) (t : ℝ) : ℝ :=
  TiltedIsing.Impl.Sos.fiberRestrictionTV
    (fun X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ =>
      Real.exp (-t * X.1.excess)) (interfacePositiveBudgetHistoryCutoff J)

private theorem interfacePositiveBudget_truncation_mono
    {h : Square → ℤ} {ω : Square → ℤ → Bool} {J K : ℕ}
    (hJK : J ≤ K) (hJ : FiberTruncation h J ω) : FiberTruncation h K ω := by
  intro v k hk
  exact hJ v k (hJK.trans_lt hk)

private theorem interfacePositiveBudget_tiltedConfigs_mono
    {n Θ₁ Θ₂ : ℕ+} {M N : ℕ} (hMN : M ≤ N) {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N := by
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  refine ⟨hσ.1, ?_, ?_⟩
  · intro c hc
    apply hσ.2.1 c
    unfold TiltedIsing.InBottomSlab at hc ⊢
    linarith
  · intro c hc
    apply hσ.2.2 c
    unfold TiltedIsing.InTopSlab at hc ⊢
    linarith

private theorem interfacePositiveBudget_referenceStep
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (i : Fin 3) (hi : AntitoneIn i φ.1) (c : Cube) (k : ℤ) :
    fiber i φ.1 c k = decide (k < charge (fiber i φ.1 c)) := by
  have hf := axisConfigTetris_eq_self_of_antitone i (Classical.choose φ.2)
    φ.1 (Classical.choose_spec φ.2) hi
  have hs := tetris_fiber_sorted i φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ (Classical.choose φ.2) φ.1
      (Classical.choose_spec φ.2) i) c
  rw [hf] at hs
  exact congrFun hs k

/-- Every unbounded complete history eventually satisfies all three source cutoffs. -/
theorem interfacePositiveBudgetHistoryCutoff_eventually
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ) :
    ∀ᶠ J : ℕ in Filter.atTop, interfacePositiveBudgetHistoryCutoff J X := by
  have hlow := TiltedIsing.Impl.Sos.sosFiberCutoff_eventually X.1.lower
  obtain ⟨MI, hI, _⟩ := X.1.interfaceAdmissible
  obtain ⟨MS, hS⟩ := X.1.lower.finalPeriodic
  let M := max MI MS
  have hIM := interfacePositiveBudget_tiltedConfigs_mono (le_max_left MI MS) hI
  have hSM := interfacePositiveBudget_tiltedConfigs_mono (le_max_right MI MS) hS
  have hgraph := graphConfiguration_of_verticalAntitone X.1.lower.finalSurface
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M X.1.lower.finalSurface hSM 2)
    X.1.lower.finalSos
  have hv := interfaceVerticalCutoff_of_slab n Θ₁ Θ₂ M X.1.interface
    X.1.lower.finalSurface hIM hSM hgraph
  filter_upwards [hlow, Filter.eventually_ge_atTop (2 * M + 5)] with J hj hJ
  exact ⟨hj, interfacePositiveBudget_truncation_mono hJ hv⟩

/-- The unchanged reference history belongs to every cutoff event. -/
theorem interfacePositiveBudgetHistoryCutoff_nonempty
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (J : ℕ) :
    ∃ X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ,
      interfacePositiveBudgetHistoryCutoff J X := by
  let L := TiltedIsing.Impl.Sos.sosExpansionEmptyHistory φ hφ
  let M := Classical.choose φ.2
  have hLM : L.finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [L, TiltedIsing.Impl.Sos.sosExpansionEmptyHistory] using
      (Classical.choose_spec φ.2)
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M L.finalSurface hLM 2
  have hfixed : tetris 2 L.finalSurface = L.finalSurface :=
    tetris_eq_self_of_antitone 2 L.finalSurface hends L.finalSos
  have hL : TiltedIsing.Impl.Sos.sosFiberCutoff J L := by
    constructor
    · intro z k hk
      exact interfacePositiveBudget_referenceStep φ 0 hφ.1 (0, z.1, z.2) k
    · intro z k hk
      exact interfacePositiveBudget_referenceStep φ 1 hφ.2.1 (z.1, 0, z.2) k
  let X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ := {
    lower := L
    verticalDefects := ∅
    verticalNonempty := by simp
    verticalSeparated := by
      intro d hd e he hne q hq r hr
      simp at hd
    interface := L.finalSurface
    interfaceAdmissible := ⟨M, hLM,
      TiltedIsing.Impl.Sos.axisAntitoneIn2_isBubbleFree n Θ₁ Θ₂ M
        L.finalSurface L.finalSos⟩
    interfaceIsPatch := by
      funext c
      simp [combineAxisDefectFamily]
    verticalTetris := hfixed
  }
  refine ⟨⟨X, interfacePositiveBudget_historyFootprintsInReference X⟩, hL, ?_⟩
  intro z k hk
  have hsorted := interfacePositiveBudget_referenceStep φ 2 hφ.2.2
    (z.1, z.2, 0) k
  have hheight := charge_column_eq_columnHeight φ.1 z
  simpa [X, L, TiltedIsing.Impl.Sos.sosExpansionEmptyHistory,
    column, setCubeCoord, hheight] using hsorted

/-- The normalized J-cutoff laws converge in total variation to the unbounded law. -/
theorem interfacePositiveBudgetCutoffTV_tendsto_zero
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (t : ℝ)
    (hfinite : interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≠ ⊤) :
    Filter.Tendsto
      (fun J : ℕ => interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
      Filter.atTop (nhds 0) := by
  let w : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ → ℝ :=
    fun X => Real.exp (-t * X.1.excess)
  have hw : Summable w := by
    have hs : Summable (fun X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ =>
        (ENNReal.ofReal (w X)).toReal) := ENNReal.summable_toReal hfinite
    exact hs.congr fun X => ENNReal.toReal_ofReal (Real.exp_nonneg _)
  have hp (X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ) : 0 < w X :=
    Real.exp_pos _
  exact TiltedIsing.Impl.Sos.fiberRestrictionTV_tendsto w hw hp
    (interfacePositiveBudgetHistoryCutoff (φ := φ) (hφ := hφ))
    (interfacePositiveBudgetHistoryCutoff_nonempty hφ)
    interfacePositiveBudgetHistoryCutoff_eventually

/-- `prop:interface-positive-budget#replacement-patch-bound`: the geometric replacement patch
and the resulting complete positive-component sum bound in the proof of Proposition 3.25 [`prop:interface-positive-budget`]. -/
def InterfaceReplacementPatchBoundStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (∀ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        (interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).Finite ∧
        ((interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).ncard : ℝ) =
          (W.card : ℝ) + h.1.excess ∧
        ∀ D ∈ physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          φ.1 (W : Set _),
          thirdStageQuotientFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceLowerHistoryReference h.1) (D : Set _) ⊆
              interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)) ∧
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))

/-- The geometric part of the replacement-patch node: each allowed lower history gives a finite
replacement patch of area `|W| + E₁₂`, and every third-stage support allowed by the final-reference
footprint test lies in that patch. -/
theorem interfaceReplacementPatchBound_geometry
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W) :
    (interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).Finite ∧
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).ncard : ℝ) =
        (W.card : ℝ) + h.1.excess ∧
      ∀ D ∈ physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        φ.1 (W : Set _),
        thirdStageQuotientFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          (interfaceLowerHistoryReference h.1) (D : Set _) ⊆
            interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _) := by
  have hcard := interfaceHistoryReplacementPatch_finite_card h.1 (W : Set _) hWφ h.2
  refine ⟨hcard.1, ?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using hcard.2
  · intro D hD
    exact interfaceReplacementPatch_supportContainment h.1 (W : Set _) D hD

/-- The exact remaining conclusions of the interface positive-budget proposition after its
collection bound: hard-core expansion, the empty-history lower bound, the finite-area upper bound,
and total-variation convergence of the normalized cutoff fiber (Proposition 3.25 [`prop:interface-positive-budget`]). -/
def InterfacePositiveBudgetComponentExpansionFinitenessStatement
    (C t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1),
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ ∧
      1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
      Filter.Tendsto (fun J : ℕ =>
        interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
        Filter.atTop (nhds 0)

/-- `eq:interface-positive-budget` (eq. (3.26) [`eq:interface-positive-budget`]): for all sufficiently
large inverse temperatures and every finite reference patch, the complete positive interface
component sum is at most `exp(εᵀᴵ_t |W|)`. The constants and threshold are shared across all
periods and monotone reference surfaces; here `εᵀᴵ_t = C exp(-t/64)`, an explicit rate with the
source's stated decay order. -/
def InterfacePositiveBudgetStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))

end TiltedIsing.Impl.Interface

end

/-!
## `eq:interface-positive-budget`

```lean
def InterfacePositiveBudgetStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))
```

* Large `t` (Proposition 3.25 [`prop:interface-positive-budget`]): `t₀ ≤ t`, with the threshold
  quantified before all references and periods.
* The finite set `W` of reference plaquettes: the finite quotient-face set `W`, restricted to
  the reference by `(W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1`.
* The sum `F_t^I(W)` of `e^{-tE}` over histories with all assigned footprints in `W`: the first
  coordinate of `interfacePositiveBudgetComponentCoefficients`, summing compatible base-component
  collections including the empty collection.
* The bound `exp(ε_t^I |W|)` of eq. (3.26) [`eq:interface-positive-budget`]: the final inequality,
  with `ε_t^I` replaced by its upper bound `interfacePositiveBudgetRate C t = C exp(-t/64)`.
* Uniformity in the reference: `C` and `t₀` occur outside the quantifiers over all periods,
  monotone surfaces, and their finite patches.
* Source decay: this explicit rate satisfies the displayed `O(exp(-t/64))` form by construction.
-/

/-!
## `prop:interface-positive-budget#replacement-patch-bound`

```lean
def InterfaceReplacementPatchBoundStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      (∀ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        (interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).Finite ∧
        ((interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)).ncard : ℝ) =
          (W.card : ℝ) + h.1.excess ∧
        ∀ D ∈ physicalFirstBudgetSupports (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          φ.1 (W : Set _),
          thirdStageQuotientFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (interfaceLowerHistoryReference h.1) (D : Set _) ⊆
              interfaceReplacementPatch n Θ₁ Θ₂ h.1.finalSurface φ.1 (W : Set _)) ∧
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))
```

* The fixed lower SOS histories and third-stage supports appear in the geometry conjunct.
* `W` is a finite quotient-face patch contained in the final reference.
* The replacement-patch finiteness and cardinality `|W^S|=|W|+E₁₂` are the first two fields,
  supplied by `interfaceHistoryReplacementPatch_finite_card`.
* The support containment `Q_S(D_δ)⊆W^S` is the final field, supplied by
  `interfaceReplacementPatch_supportContainment`.
* The final inequality is `F^I_t(W)≤exp(ε^I_t|W|)`, with rate
  `C exp(-t/64)`. The shifted lower-history sum estimate is supplied separately by
  `interfaceReplacementPatch_historySumComparison` and
  `interfaceLowerHistoryThirdStageSum_uniformBound`.
* This Prop declaration records the complete source target; it does not itself supply the
  analytic identification proof.
-/

/-!
## `prop:interface-positive-budget#component-expansion-finiteness`

```lean
def InterfacePositiveBudgetComponentExpansionFinitenessStatement
    (C t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1),
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ ∧
      1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
      Filter.Tendsto (fun J : ℕ =>
        interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
        Filter.atTop (nhds 0)
```

* Exact component expansion: the first equality is the hard-core sum of products of `c_t^I(P)`
  over component footprints contained in `φ` with pairwise disjoint triangle supports.
* Finiteness and area bound: `Z` is the sum over actual complete histories with independently
  witnessed slabs and no common finite-cylinder cutoff; the lower bound is the empty history and
  the upper bound uses the reference face count `N₀=(interfaceQuotientFaces ...).ncard`.
* Truncation: the last clause is total-variation convergence of the `J`-cutoff law on the
  unbounded complete-history carrier toward its unbounded law.
* The constants are the same `C,t₀` as in the displayed positive-budget bound.
* This is a statement, not a proof of the hard-core expansion or TV limit.
-/

/-!
## Parent proposition statement — `prop:interface-positive-budget`

The parent retains the absolute rate from the displayed equation and adds precisely the full-fiber
conclusions at Proposition 3.25 [`prop:interface-positive-budget`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge Filter Topology
open scoped ENNReal

def InterfacePositiveBudgetPropStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
      (∀ (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
        (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
        (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
          ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))) ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ ∧
      1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
      Filter.Tendsto (fun J : ℕ =>
        interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
        Filter.atTop (nhds 0)

end TiltedIsing.Impl.Interface

end

/-!
## `prop:interface-positive-budget`

```lean
def InterfacePositiveBudgetPropStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
      (∀ (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
        (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
        (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W ≤
          ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))) ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ hφ =
        interfacePositiveBudgetHardCoreComponentSum n Θ₁ Θ₂ t φ hφ ∧
      1 ≤ interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ ∧
      interfacePositiveBudgetFullFiberZ n Θ₁ Θ₂ t φ ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t *
          (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard)) ∧
      Filter.Tendsto (fun J : ℕ =>
        interfacePositiveBudgetCutoffTV (φ := φ) (hφ := hφ) J t)
        Filter.atTop (nhds 0)
```

* `t₀ ≤ t` and the periods/reference quantifiers: the binders occur in the source order, with `C`
  and `t₀` outside all surface data. The rate is the same `C exp(-t/64)` used in the uniform
  equation statement above.
* Finite reference patch `W` and `F^I_t(W)`: the first conjunct quantifies every finite quotient
  face patch in `interfaceQuotientFaces` and uses the first coefficient coordinate.
* Exact full-fiber component expansion: the equality uses the unbounded complete-history sum and
  sums products of the single-component coefficients over footprints in `φ` with pairwise
  disjoint triangle supports.
* `1 ≤ Z ≤ exp(ε^I_t N₀)`: the next two inequalities use the empty history and the quotient-face
  count `(interfaceQuotientFaces ...).ncard` for `N₀`.
* Normalized fiber total variation as `J → ∞`: the last clause is the `ℓ¹` total-variation limit
  of the `J`-cutoff law on the unbounded complete-history carrier toward its unbounded law.
* Uniformity in `φ`: the rate constant and threshold are shared across periods and monotone
  references, as supplied by the uniform actual history-sum bound.
* The declaration is a statement; it does not assert a proof of the full-fiber identity or
  of the normalized-law limit.
-/
