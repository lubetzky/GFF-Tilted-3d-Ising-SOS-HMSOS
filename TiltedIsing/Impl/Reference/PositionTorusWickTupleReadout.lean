-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
public import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.GMT17NativeBareAction
import TiltedIsing.Impl.Reference.PositionSubsetReadout
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Tactic

/-! # Receiving readout of the trimmed Wick rows of one ordered tuple

The trimmed Wick branches of one ordered tuple of incoming words, summed
over all contracted retained subsets, read out on a translation-neutral
receiving coordinate to the outgoing field division, the incoming
conversions and the order factor times the unit-scaled subset rows, minus
the finite contacts. For a connected tuple on the selected torus the
unit-scaled subset rows sum to the rooted field-divided native cumulant
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A restored exterior word of degree `f` has no coordinate off degree `f`. -/
theorem nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne {f m : ℕ} (c L T : ℝ)
    [Fact (0 < T)] (a : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) {u : Finset (Fin (4*irDim c L))}
    (hu : u.card ≠ f) :
    (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs V) = 0 := by
  rw [coord_nativeSuccessorPairedJetWord]
  unfold nativeSuccessorPairedJetCoord
  simp only [GMT17Native.word_coord_eq_zero_of_card_ne _ u hu, VectorMeasure.integral_zero]

/-- The retained subsets of a tuple form a finite type, through their slots. -/
noncomputable instance nativePositionRetainedSubsetFintype {r : ℕ} {f : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} : Fintype (NativePositionRetainedSubset f β) :=
  Fintype.ofInjective NativePositionRetainedSubset.slots (by
    rintro ⟨K, _, _, _⟩ ⟨K', _, _, _⟩ hEq
    change K = K' at hEq
    subst K'
    rfl)

/-- The subset row with an order factor and incoming conversions is the
corresponding multiple of the unit-scaled subset row. -/
theorem NativePositionRetainedSubset.coefficient_eq_smul_unit
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (geometry : NativePositionShellGeometry)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    K.coefficient geometry root dirs keep U inputScale orderFactor =
      (orderFactor * ∏ i, inputScale i ^ (f i / 2)) •
        K.coefficient geometry root dirs keep U (fun _ => 1) 1 := by
  have h1 := nativePositionSubsetCoefficient_eq_scaledHistorySum K geometry root dirs keep U
    inputScale orderFactor
  have h2 := nativePositionSubsetCoefficient_eq_scaledHistorySum K geometry root dirs keep U
    (fun _ => 1) 1
  dsimp only at h1 h2
  rw [h1, h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [smul_smul]
  congr 1
  simp only [one_pow, Finset.prod_const_one, one_mul, mul_one]
  ring

/-- A retained subset with fewer contracted pairs than the tuple order
needs edges has no Wick history, so its row vanishes. -/
theorem NativePositionRetainedSubset.coefficient_eq_zero_of_pairs_lt
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (hK : K.pairs < r)
    (geometry : NativePositionShellGeometry)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    K.coefficient geometry root dirs keep U inputScale orderFactor = 0 := by
  classical
  have hEmpty : IsEmpty (JetKernelOneStepWickHistories K.occurrences.blackVertex
      K.occurrences.whiteVertex) := by
    refine ⟨fun x => ?_⟩
    have hc := wickSpanningTrees_card x.1.property
    have hl := (contractionHistoryBlack_nodup x.2.val).length_le_card
    rw [contractionHistoryBlack_length, Fintype.card_fin, Finset.length_toList] at hl
    rw [Fintype.card_fin] at hc
    omega
  unfold NativePositionRetainedSubset.coefficient
  exact Finset.sum_of_isEmpty _

/-- With even incoming degrees, the positive balanced slot families are
exactly the retained subsets. -/
@[expose] noncomputable def nativePositionRetainedSubsetSlotsEquiv
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (β : ∀ i, Fin (f i) → Bool × Bool) :
    {k : ∀ l, Finset (Fin (f l)) // 0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced β k} ≃
      NativePositionRetainedSubset f β where
  toFun := nativePositionRetainedSubsetOfSlots hf β
  invFun K := ⟨K.slots, K.positive, K.balanced⟩
  left_inv _ := rfl
  right_inv K := by cases K; rfl

/-- The trimmed Wick branches of one ordered tuple, summed over all
contracted retained subsets, read out on a translation-neutral receiving
coordinate to the outgoing field division, the order factor and incoming
conversions times the unit-scaled subset rows, minus the finite contacts
of the scaled rows. Only the degree `u.card` contributes to the first sum,
so its outgoing division is uniform. -/
theorem nativePositionShellCoefficients_wickTuple_maskedCoord_T
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (geometry : NativePositionShellGeometry)
    (c L T ε κ : ℝ) [Fact (0 < T)] [Fact (0 < ε*T)] [Fact (0 < (ε/2)*T)]
    (hε : 0 < ε) (hκ : 0 < κ) (j : ℕ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (markedInputDivisor ordinaryOutputDivisor : ℂ)
    (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
    (m : Fin 2) (r : ℕ) (p : NativePositionShellTuple I m r) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let ζm : ℂ := if m = 0 then ordinaryOutputDivisor else 1
    let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
    let scale (k : Fin (r+1)) : ℂ :=
      if nativePositionTupleSector m k = 0 then 1 else markedInputDivisor⁻¹
    let dirsP := fun i => labels.directions _ (p i)
    let W (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :=
      K.coefficient geometry 0 dirsP nativePositionTupleSource (fun i => U _ (p i)) scale factor
    let W₁ (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :=
      K.coefficient geometry 0 dirsP nativePositionTupleSource (fun i => U _ (p i))
        (fun _ => 1) 1
    let trim (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) := K.trim dirsP (nativePositionSourceDegree_le m)
    (∀ K, IsFiniteMeasure (W₁ K).variation) →
    (∀ K, 0 < K.pairs →
      (∫⁻ x, referenceUV_torusSteinerWeight (ε*T) κ (ε • x) ∂(W K).variation) < ⊤) →
    (∀ K, 0 < K.pairs → ∀ b,
      IsFiniteMeasure ((trim K).measure (nativePositionTrimGeometryT T ε hε) (W K) b).variation) →
    (∀ Z, read (Q Z) = read Z) →
    (∑ l : NativePositionWickBranch labels m p,
        read (Q (nativeSuccessorPairedJetWord c L T a l.1.val.colors
          ((trim l.1.val).directions l.2)
          (nativePositionShellCoefficients labels contacts geometry
            (nativePositionTrimGeometryT T ε hε) markedInputDivisor ordinaryOutputDivisor
            U localRows m (.wick r p l.1.val l.1.property l.2))))) =
      ζm⁻¹ ^ (u.card / 2) * (factor * ∏ i, scale i ^ (labels.degree _ (p i) / 2)) *
          (∑ K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
              (fun i => labels.colors _ (p i)) // 0 < K.pairs},
            read (nativeSuccessorPairedJetWord c L T a K.val.colors
              (K.val.directions dirsP) (W₁ K.val))) -
        ∑ K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
            (fun i => labels.colors _ (p i)) // 0 < K.pairs},
          ζm⁻¹ ^ (K.val.degree / 2) *
            (trim K.val).contactReadT c L T ε hε a K.val.colors read (W K.val) := by
  intro Q read ζm factor scale dirsP W W₁ trim hFin hU hRows hMask
  let z : ℂ := factor * ∏ i, scale i ^ (labels.degree _ (p i) / 2)
  have hW (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i))) : W K = z • W₁ K :=
    K.coefficient_eq_smul_unit geometry 0 dirsP nativePositionTupleSource
      (fun i => U _ (p i)) scale factor
  have hWfin (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i))) : IsFiniteMeasure (W K).variation := by
    have := hFin K
    rw [hW K, VectorMeasure.variation_smul]
    infer_instance
  have hK (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i)) // 0 < K.pairs}) :
      (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a K.val.colors
          ((trim K.val).directions b)
          (nativePositionShellCoefficients labels contacts geometry
            (nativePositionTrimGeometryT T ε hε) markedInputDivisor ordinaryOutputDivisor
            U localRows m (.wick r p K.val K.property b))))) =
        ζm⁻¹ ^ (u.card / 2) * z * read (nativeSuccessorPairedJetWord c L T a K.val.colors
            (K.val.directions dirsP) (W₁ K.val)) -
          ζm⁻¹ ^ (K.val.degree / 2) *
            (trim K.val).contactReadT c L T ε hε a K.val.colors read (W K.val) := by
    have := hWfin K.val
    have := hFin K.val
    have H : (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a K.val.colors
          ((trim K.val).directions b)
          (nativePositionShellCoefficients labels contacts geometry
            (nativePositionTrimGeometryT T ε hε) markedInputDivisor ordinaryOutputDivisor
            U localRows m (.wick r p K.val K.property b))))) =
        ζm⁻¹ ^ (K.val.degree / 2) *
          (read (Q (nativeSuccessorPairedJetWord c L T a K.val.colors
              (K.val.directions dirsP) (W K.val))) -
            (trim K.val).contactReadT c L T ε hε a K.val.colors read (W K.val)) :=
      nativePositionShellCoefficients_wick_maskedCoord_T labels contacts geometry c L T ε κ hε hκ
        j a u hNeutral markedInputDivisor ordinaryOutputDivisor U localRows m r p K.val K.property
        (hU K.val K.property) (hRows K.val K.property) hMask
    rw [H, hMask, hW K.val, nativeSuccessorPairedJetWord_coord_smul c L T a K.val.colors
      (K.val.directions dirsP) u hNeutral (W₁ K.val) z, mul_sub]
    congr 1
    by_cases hd : u.card = K.val.degree
    · rw [hd]
      ring
    · rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a K.val.colors
        (K.val.directions dirsP) (W₁ K.val) hd]
      ring
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun K _ => hK K, Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- On the selected torus, the unit-scaled rows of the contracted retained
subsets of a connected tuple read out on a translation-neutral receiving
coordinate to `1/r!` times the native field-divided Gaussian cumulant.
The uncontracted subsets of a connected tuple have no Wick history. -/
theorem selectedPositionTorusContractedTuple_coord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} (hr : 0 < r) {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l a, (dirs l a).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let input l := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)
    read 1 = 0 →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    (∑ K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        read (nativeSuccessorPairedJetWord c L T a K.val.colors (K.val.directions dirs)
          (K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U
            (fun _ => 1) 1))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant cov
        (fun l => splitAlg (substitute (input l))))) := by
  classical
  intro D c T a read cov input h0 hNeutral
  have H := selectedPositionTorusConnectedTuple_coord_eq_cumulant P i g j hz hL hf β dirs hDirs
    keep U u h0 hNeutral
  let F (K : NativePositionRetainedSubset f β) : ℂ :=
    read (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs)
      (K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1))
  have hAll : (∑ K, F K) = (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      cov (fun l => splitAlg (substitute (input l))))) := by
    rw [← H, ← (nativePositionRetainedSubsetSlotsEquiv hf β).sum_comp F]
    rfl
  have hZero (K : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs}) : F K.val = 0 := by
    have hc := K.val.coefficient_eq_zero_of_pairs_lt (by have := K.property; omega)
      (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1
    dsimp only [F]
    rw [hc, ← zero_smul ℂ (0 : VectorMeasure ((Fin K.val.degree ⊕ Fin m) → ℝ × ℝ) ℂ)]
    have : IsFiniteMeasure (0 : VectorMeasure ((Fin K.val.degree ⊕ Fin m) → ℝ × ℝ) ℂ).variation := by
      rw [VectorMeasure.variation_zero]
      infer_instance
    rw [nativeSuccessorPairedJetWord_coord_smul c L T a K.val.colors (K.val.directions dirs) u
      hNeutral 0 0, zero_mul]
  rw [← hAll, ← Fintype.sum_subtype_add_sum_subtype (fun K => 0 < K.pairs) F,
    Finset.sum_eq_zero fun K _ => hZero K, add_zero]

/-- A torus Taylor branch of a finite row with finite outgoing weighted
mass has finite variation. -/
theorem NativePositionTrim.measure_isFiniteMeasure_T {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (b : trim.Branch) (hf : 0 < f)
    (T κ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤) :
    IsFiniteMeasure (trim.measure (nativePositionTrimGeometryT T r hr) U b).variation := by
  have h := nativePositionTorusTrimBranch_mass_le trim b hf T κ 1 r hr hκ zero_le_one U
  have hRHS : nativeJetMass T κ 1 (r/2) r dirs U < ⊤ := by
    unfold nativeJetMass
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU
  have hLHS := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hRHS)
  unfold nativeJetMass at hLHS
  have hI : (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*T) κ (fun i => (r/2) • x i)
      ∂(trim.measure (nativePositionTrimGeometryT T r hr) U b).variation) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hLHS with h | h | h
    · exact h.2
    · exact absurd (ENNReal.ofReal_eq_zero.mp h) (not_le.mpr (by positivity))
    · rw [h]
      exact ENNReal.zero_lt_top
  have : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
  refine ⟨?_⟩
  calc _ = ∫⁻ _, 1 ∂(trim.measure (nativePositionTrimGeometryT T r hr) U b).variation :=
        lintegral_one.symm
    _ ≤ _ := lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le _ κ hκ.le _
    _ < ⊤ := hI

/-- On the selected torus, a retained subset row of finite incoming rows
with finite incoming weighted masses is finite and has finite weighted
mass at every Steiner rate up to a fixed threshold. -/
theorem selectedPositionTorusSubsetCoefficient_finite_weighted
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
        ∀ (keep : Fin m → Σ i, Fin (src i)) (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        (∀ k, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U k).variation) < ⊤) →
        IsFiniteMeasure (K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep U
            inputScale orderFactor).variation ∧
          (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
            ∂(K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep U
              inputScale orderFactor).variation) < ⊤ := by
  classical
  obtain ⟨B, κ₀, _, hκ₀, hHist⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ κ hκ hk r m f src β K root dirs hDirs hEven keep inputScale
    orderFactor U _ hM
  let A := K.occurrences
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let w (x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
  let Good (μ : VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ) : Prop :=
    IsFiniteMeasure μ.variation ∧ (∫⁻ x, w x ∂μ.variation) < ⊤
  have hRow (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      Good (nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
        A K.pick H root χ ψ dirs keep anchor U 1) := by
    obtain ⟨coeff, hCoeff, hMass, -⟩ := hHist i g j hz hL κ hκ hk A
      (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1)
      (Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)) K.pick χ ψ keep anchor dirs
      hDirs rfl rfl H hEven K.degree_even root
    have hEq : coeff U = nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
        A K.pick H root χ ψ dirs keep anchor U 1 := by
      rw [hCoeff U]
      exact congrArg _ (nativeCenteredRetainedWord_coord_eq_one K.degree)
    obtain ⟨hFin, hW, -⟩ := hMass U
    rw [← hEq]
    refine ⟨hFin, hW.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun k _ => hM k) ?_)⟩
    exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have hC := nativePositionSubsetCoefficient_eq_scaledHistorySum K
    (nativePositionShellGeometryT D g j L) root dirs keep U inputScale orderFactor
  dsimp only at hC
  change Good _
  rw [hC]
  refine Finset.sum_induction _ Good ?_ ?_ fun H _ => ?_
  · rintro μ ν ⟨hμ, hμw⟩ ⟨hν, hνw⟩
    refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_add_le, ?_⟩
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hμw, hνw⟩
  · refine ⟨?_, ?_⟩ <;> rw [VectorMeasure.variation_zero]
    · infer_instance
    · simp
  · obtain ⟨hFin, hW⟩ := hRow H
    refine ⟨?_, ?_⟩ <;> rw [VectorMeasure.variation_smul]
    · infer_instance
    · rw [lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hW

/-- On the selected torus, the trimmed Wick branches of one connected
ordered tuple of finite incoming rows with finite weighted masses read out
on a translation-neutral receiving coordinate to the outgoing field
division, the order factor and incoming conversions, and `1/r!` times the
native field-divided Gaussian cumulant of the restored incoming words,
minus the finite contacts of the contracted subset rows. -/
theorem selectedPositionTorusWickTuple_maskedCoord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C)
        (markedInputDivisor ordinaryOutputDivisor : ℂ)
        (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
        (m : Fin 2) {r : ℕ}, 0 < r → ∀ (p : NativePositionShellTuple I m r)
        (u : Finset (Fin (4*irDim c L))),
      (∀ k l, (labels.directions _ (p k) l).length ≤ 2) →
      ∀ [∀ k, IsFiniteMeasure (U _ (p k)).variation],
      (∀ k, (∫⁻ y, referenceUV_torusSteinerWeight (R*(c/2*L)) κ (fun l => R • y l)
        ∂(U _ (p k)).variation) < ⊤) →
      let T := c/2*L
      let Q := nativeReceivingLowModeProjection c L j
      let read := (basis _).coord u
      let ζm : ℂ := if m = 0 then ordinaryOutputDivisor else 1
      let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
      let scale (k : Fin (r+1)) : ℂ :=
        if nativePositionTupleSector m k = 0 then 1 else markedInputDivisor⁻¹
      let dirsP := fun k => labels.directions _ (p k)
      let geometry := nativePositionShellGeometryT D g j L
      let trimGeometry := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
      let Wt (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) :=
        K.coefficient geometry 0 dirsP nativePositionTupleSource (fun k => U _ (p k)) scale factor
      let trim (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) := K.trim dirsP (nativePositionSourceDegree_le m)
      let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
      let input k := nativeSuccessorPairedJetWord c L T a (labels.colors _ (p k)) (dirsP k)
        (U _ (p k))
      read 1 = 0 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, read (Q Z) = read Z) →
      (∑ l : NativePositionWickBranch labels m p,
          read (Q (nativeSuccessorPairedJetWord c L T a l.1.val.colors
            ((trim l.1.val).directions l.2)
            (nativePositionShellCoefficients labels contacts geometry trimGeometry
              markedInputDivisor ordinaryOutputDivisor U localRows m
              (.wick r p l.1.val l.1.property l.2))))) =
        ζm⁻¹ ^ (u.card / 2) * (factor * ∏ k, scale k ^ (labels.degree _ (p k) / 2)) *
            ((r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant cov
              (fun k => splitAlg (substitute (input k)))))) -
          ∑ K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
              (fun k => labels.colors _ (p k)) // 0 < K.pairs},
            ζm⁻¹ ^ (K.val.degree / 2) *
              (trim K.val).contactReadT c L T R (inv_pos.mpr (pow_pos zero_lt_two _)) a
                K.val.colors read (Wt K.val) := by
  classical
  obtain ⟨κ₀, hκ₀, hFW⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D c R a hz L hL _ _ _ κ hκ hk I C labels contacts markedInputDivisor
    ordinaryOutputDivisor U localRows m r hr p u hDirs _ hM T Q read ζm factor scale dirsP
    geometry trimGeometry Wt trim cov input h0 hNeutral hMask
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hEven : ∀ k, Even (labels.degree _ (p k)) := fun k => labels.even _ _
  have hFin (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) :=
    hFW i g j hz hL κ hκ.le hk K 0 dirsP hDirs hEven nativePositionTupleSource (fun _ => 1) 1
      (fun k => U _ (p k)) hM
  have hScaled (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) :=
    hFW i g j hz hL κ hκ.le hk K 0 dirsP hDirs hEven nativePositionTupleSource scale factor
      (fun k => U _ (p k)) hM
  have hA := nativePositionShellCoefficients_wickTuple_maskedCoord_T labels contacts geometry
    c L T R κ hR hκ j a u hNeutral markedInputDivisor ordinaryOutputDivisor U localRows m r p
    (fun K => (hFin K).1) (fun K _ => (hScaled K).2)
    (fun K _ b => by
      have := (hScaled K).1
      exact NativePositionTrim.measure_isFiniteMeasure_T (trim K) b K.degree_pos T κ R hR hκ
        (Wt K) (hScaled K).2) hMask
  have hB := selectedPositionTorusContractedTuple_coord_eq_cumulant P i g j hz hL hr hEven
    (fun k => labels.colors _ (p k)) dirsP hDirs nativePositionTupleSource (fun k => U _ (p k)) u
    h0 hNeutral
  rw [hA, hB]

end TiltedIsing.Impl.Reference.Packet7R1
