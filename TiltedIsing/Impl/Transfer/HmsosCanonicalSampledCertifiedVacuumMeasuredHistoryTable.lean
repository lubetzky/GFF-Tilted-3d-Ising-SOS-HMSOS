-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedVacuumScalarIdentity
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedVacuumTaylorMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumMeasuredTaylor
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumWindingTaylorSummability
import Mathlib.Tactic

/-! # Assemble the certified field-free measured history table -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG
open scoped Classical ENNReal NNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The measured field-free colour as a joint source function. The
finite sum includes each nonempty set of marked children once. -/
@[expose] noncomputable def hmsosSampledShell_measuredVacuumColour
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d r : ℕ}
    (p : HmsosSampledShellVacuumRetainedIndex d (r + 1))
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (κ ρ s cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (A : CoefficientRgFiniteSource E) : ℂ :=
  let coeff := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V (P A)
  ∑ M : ((Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty),
    ∑ y, hmsosSampledShell_vacuumColourEngineering Γ p.1 p.2.val u ρ cg
      (fun i => hmsosSampledShell_vacuumColourChild Γ ρ s (p.1 i) (p.2.val i)
        (fun word => coeff (decide (i ∈ M.val), word))) y

private theorem vacuumMeasuredColour_analyticAt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d r : ℕ}
    (p : HmsosSampledShellVacuumRetainedIndex d (r + 1))
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (κ ρ s cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (hP : ∀ q, AnalyticAt ℂ (fun A => P A q) 0) :
    AnalyticAt ℂ (hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P) 0 := by
  unfold hmsosSampledShell_measuredVacuumColour
  dsimp only
  apply Finset.univ.analyticAt_fun_sum
  intro M _
  apply Finset.univ.analyticAt_fun_sum
  intro y _
  unfold hmsosSampledShell_vacuumColourEngineering
  dsimp only
  split_ifs
  · apply analyticAt_const.fun_mul
    apply AnalyticAt.fun_mul _ analyticAt_const
    apply Finset.univ.analyticAt_fun_prod
    intro i _
    unfold hmsosSampledShell_vacuumColourChild
    dsimp only
    split_ifs
    · apply analyticAt_const.fun_mul
      unfold hmsosSampledShell_completeInputCoefficient
      dsimp only
      split_ifs
      · exact hP _
      · exact analyticAt_const
    · exact analyticAt_const
  · exact analyticAt_const

/-- The fixed labelled Taylor tuple on a retained complete vacuum
colour. This coefficient-level comparison preserves the original
ordinary chart, native position coefficient, and the two Wick
readouts. It is independent of the source amplitude and Taylor
convergence. -/
@[expose] def HmsosSampledVacuumMeasuredCoefficientLiftAt
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j d : ℕ) (κ ρ cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ) : Prop :=
  let s := infraredScale D.shell j
  let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
  ∀ (r : ℕ) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)),
    let t := ((hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d) p).val
    let native (z : HmsosSampledVacuumColourPositions t) (a : CoefficientRgFiniteSource E) :=
      sourceRGRunningVacuumTerm D g H V₀ (coefficientRgFirstStepSourceField w D.shell.p) j a
        ⟨r, t, z⟩
    ∀ (m : ℕ) (e : Fin (m + 1) → E),
      coefficientRgSourceTaylorReadout
          (hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P) e =
        (∑' z, coefficientRgSourceTaylorReadout (native z) e) +
          hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V₀ w τ j ρ cg .principal
            (Subtype.val ∘ e) t +
          hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V₀ w τ j ρ cg .long
            (Subtype.val ∘ e) t

/-- At a certified member, the scalar table follows from the exact
coefficient periodization on each complete retained colour. The
planar interchange and the two absolute winding series follow from
the certified fixed-mark estimates. -/
theorem HmsosFiniteSourceCertificate.vacuumMeasuredHistoryTableAt_of_coefficientLift
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ βTable : ℝ, ∃ NTable : Finset CoefficientRgEdge → ℕ,
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βTable ≤ β →
    ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      (v : LiquidHoneycombWeights) (hv : v ∈ W.weights),
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V₀ := Q.matched.initialInteraction
    ∀ (T : RGTorusShape), T ∈ ((FH K hK).slice β).tori →
    ∀ (y : Fin 3 → ℂ) (j d : ℕ), C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell j →
    ∀ (E : Finset CoefficientRgEdge), NTable E ≤ T.scale →
    ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ B.r E →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    let P (a : CoefficientRgFiniteSource E) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D g H V₀ Q.kernel j a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    ∀ (V : FiniteVolumeJetChart Γ),
      HmsosSampledVacuumMeasuredCoefficientLiftAt Γ D g H V₀ Q.kernel τ j d
          (C.data.C.κ / 2) C.data.C.ρ cg V P →
      HmsosSampledVacuumMeasuredHistoryTableAt Γ D g H V₀ Q.kernel τ j d
          (C.data.C.κ / 2) C.data.C.ρ cg V P A := by
  obtain ⟨βNative, hNative⟩ := h.planarVacuumTaylorMassAt
  obtain ⟨βWind, NWind, hWind⟩ := h.vacuumWindingColourTaylorSummabilityAt
  refine ⟨max βNative βWind, NWind, ?_⟩
  intro β hlarge hβTable hβ ξ hξ v hv C Q
  let _ := Q.ord
  intro D g H V₀ T hT y j d hFloor E hN A hA Γ τ cg P V hLift
  have hθ (x : ℤ × ℤ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1 := by
    simp only [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p
    (torusFirstStepOrientationCharacter y)⁻¹ hθ
  obtain ⟨R, hR, hAnalytic, hZero, hMass⟩ :=
    hNative E β hlarge ((le_max_left _ _).trans hβTable) hβ ξ hξ v hv j
  have hR₀ : 0 < R := by exact_mod_cast (B.r_pos E).trans hR
  have hSum := hWind β hlarge ((le_max_right _ _).trans hβTable) hβ ξ hξ v hv
    T hT y j hFloor E hN A hA
  intro r p t native measured winding
  let s := infraredScale D.shell j
  let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
  let embed (z : HmsosSampledVacuumColourPositions t) : SourceRGRunningVacuumIndex := ⟨r, t, z⟩
  have hEmbed : Function.Injective embed := by
    intro a b hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)).2
  obtain ⟨hAbs, hEval, hTaylor⟩ := hmsosSampledVacuum_colourTaylor_of_weightedBasis
    _ embed hEmbed hR₀ hAnalytic hZero hMass A (hA.trans_lt hR)
  have hMeasured := h.vacuumMeasuredColourTaylorAt β hlarge hβ ξ hξ v hv
    j A hA Γ τ hτ p (C.data.C.κ / 2) C.data.C.ρ cg V
  refine ⟨by simpa only [native, one_smul, embed] using hAbs, hMeasured, hEval, ?_,
    hSum .principal r t, hSum .long r t⟩
  let measuredJoint :=
    hmsosSampledShell_measuredVacuumColour Γ τ p u (C.data.C.κ / 2) C.data.C.ρ s cg V P
  have hWord (q : HmsosSampledShellAbsoluteWord Γ d) : AnalyticAt ℂ (fun a => P a q) 0 := by
    obtain ⟨⟨_, hp⟩, _⟩ := h.vacuumPlanarWordSeriesAt β hlarge hβ ξ hξ v hv j E Γ τ hτ
      (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    exact hp.analyticAt
  have hJoint : AnalyticAt ℂ measuredJoint 0 :=
    vacuumMeasuredColour_analyticAt Γ τ p u (C.data.C.κ / 2) C.data.C.ρ s cg V P hWord
  have hLine : measured = fun a => measuredJoint (a • A) := rfl
  intro m
  rw [hLine, hmsosSampledVacuum_diagonalTaylor_eq_sourceTaylorSum hJoint, hTaylor m,
    coefficientRgSourceTaylorSum]
  let N (e : Fin (m + 1) → E) := ∑' z, coefficientRgSourceTaylorReadout
    (fun a => sourceRGRunningVacuumTerm D g H V₀ (coefficientRgFirstStepSourceField Q.kernel D.shell.p)
      j a (embed z)) e
  let W (part : HmsosSampledShellWindingPart) (e : Fin (m + 1) → E) :=
    hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V₀ Q.kernel τ j C.data.C.ρ cg part
      (Subtype.val ∘ e) t
  have hTerm (e : Fin (m + 1) → E) :
      coefficientRgSourceTaylorReadout measuredJoint e * (∏ i, A (e i)) =
        (∏ i, A (e i)) * N e +
          (∏ i, A (e i)) * W .principal e + (∏ i, A (e i)) * W .long e := by
    have he : coefficientRgSourceTaylorReadout measuredJoint e = N e + W .principal e + W .long e :=
      hLift r p m e
    rw [he, mul_comm, mul_add, mul_add]
  simp only [hTerm, Finset.sum_add_distrib]
  have hP : winding .principal m = ∑ e, (∏ i, A (e i)) * W .principal e := rfl
  have hL : winding .long m = ∑ e, (∏ i, A (e i)) * W .long e := rfl
  rw [hP, hL]
  show ((∑ e, (∏ i, A (e i)) * N e) + _ + _) -
    (∑ e, (∏ i, A (e i)) * N e) = _
  abel

/-- The certified physical stop consumes only the fixed-tuple
coefficient lift. The temperature and support-size thresholds are
chosen before the frame and its member. -/
theorem HmsosFiniteSourceCertificate.vacuumScalarCommonLiftAtStop_of_coefficientLift
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ βTable : ℝ, ∃ NTable : Finset CoefficientRgEdge → ℕ,
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βTable ≤ β →
    ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (w : LiquidHoneycombWeights) (hw : w ∈ W.weights),
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    let δ := coefficientRgMovingScale B.MP.Cd B.MP.cd β
    ∀ {N₀ : ℕ}
      (read : LastModeSampledStoppedReadoutWithQuantitativeIncomingAt hβ
        (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ C.data.lo.val C.data.C
        δ C.data.Cr C.data.Cu (C.frame.cut v) B.MP.c.val (C.mass.val * δ) C.bounds)
      (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori) (hN : N₀ ≤ T.scale)
      (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
      {E : Finset CoefficientRgEdge}, NTable E ≤ T.scale →
      ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ B.r E →
    let S := (read.2.2 T hT hN y hy).choose
    let incoming := read.incoming T hT hN y hy
    let D := M.chart
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let d := Fintype.card (FiniteVolumeBBFGrid Γ)
    let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
    let G := hmsosSampledShell_physicalGrid D M.history Γ θ grid
    let V := (incoming.ordinaryComparisonAt (c := 0)
      (mul_nonneg B.MP.Cd_pos.le (Real.exp_nonneg _)) (le_refl (C.bounds.wind * δ))
      (half_pos C.bounds.rate_pos).le).choose
    let P j (a : CoefficientRgFiniteSource E) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      @hmsosSampledFiniteMixed_planarWord Q.ord Q.cutoff Q.matched.normalizedShells Q.matched.prescribedHistory
        Q.matched.initialInteraction Q.kernel j E a Γ (hmsosSampledFiniteMixed_liftPhase τ)
        (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    let κ := C.data.C.κ / 2
    let ρ := C.data.C.ρ
    let vacuumRow j V := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ (infraredScale D.shell j) V
    ∀ j < S.J + 1,
      @HmsosSampledVacuumMeasuredCoefficientLiftAt Q.ord Γ inferInstance Q.cutoff Q.matched.normalizedShells
        Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel τ j d κ ρ cg (V j) E (P j) →
      ∃ principal long,
        HmsosSampledFiniteVacuumRetainedCommonLiftAt h β hlarge hβ ξ hξ w hw T y j d A
          (fun r => vacuumRow j (V j) (P j A) r - vacuumRow j (V j) 0 r) principal long := by
  obtain ⟨βTable, NTable, hTable⟩ := h.vacuumMeasuredHistoryTableAt_of_coefficientLift
  refine ⟨βTable, NTable, ?_⟩
  intro β hlarge hβTable hβ ξ hξ w hw C Q v M δ N₀ read T hT hN y hy
    E hNTable A hA S incoming D Γ θ τ d site grid G V P cg κ ρ vacuumRow j hj hLift
  have hD : D = Q.cutoff :=
    (C.atFrame β hlarge hβ ξ hξ w hw).2.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hStop : C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell (S.J + 1) :=
    (read.2.2 T hT hN y hy).choose_spec.2.1
  have hFloor : C.data.lo.val ≤ (T.scale : ℝ) * infraredScale Q.cutoff.shell j := by
    rw [← hD]
    exact hStop.trans (mul_le_mul_of_nonneg_left
      (jetKernelOneStep_scale_antitone D.shell hj.le) (Nat.cast_nonneg _))
  have hTwist : τ = finiteVolumeBBFFlavorTwist Q.cutoff.shell.p θ :=
    congrArg (fun cutoff : AdaptedInfraredCutoffData => finiteVolumeBBFFlavorTwist cutoff.shell.p θ) hD
  have hThis := hTable β hlarge hβTable hβ ξ hξ w hw T hT y j d hFloor E hNTable A hA (V j)
  rw [← hTwist] at hThis
  exact h.vacuumScalarCommonLiftAtStop_of_measuredHistoryTable β hlarge hβ ξ hξ w hw
    read T hT hN y hy A j hj (hThis hLift)

end TiltedIsing.Impl.Transfer

end
