-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceRoot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceIntact

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Matrix Topology ENNReal InnerProductSpace

attribute [local instance] Classical.propDecidable

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

variable {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
  {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
  {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- The short rooted activity prices the two projected pressure patches on
each kept planar lift of the original native endpoint. -/
@[expose] def UVSectionS8ShortProjectedActivityCap
    (d : UVSectionS8PhysicalDatum F P β) (η M : ℝ) (A : UVNativeFieldEndpoint d.T → ℝ≥0∞) : Prop :=
  ∀ (p : UVNativeFieldEndpoint d.T) (lift : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice d.T.basis)) (lift.support : Set HexVertex)),
    p.map id Subtype.val = lift.project d.T hi → UVSectionKeep F d.T 0 lift →
    let patch tag := vacuumPlanarInputPatch P.packingSize (P.packing d.i) tag lift
    let det tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch d.T P.packingSize
      (P.packing d.i) tag lift hi) (torusEntropyPatches_actualBerezinPatchKernel d.T d.i.val d.G.twist)).det‖
    let coeff tag := vacuumTorusEndpointSplitMass d.Q d.hT d.i.val d.G.twist tag p
    (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
      (∑ tag, ENNReal.ofReal (coeff tag / det tag * (Real.exp (5 * η * (patch tag).1) *
        (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
          Fintype.card (patch tag).2.2.Residual))) ≤ A p

private theorem uvSectionS8ShortAllocatedPrices_of_projectedActivity
    (d : UVSectionS8PhysicalDatum F P β) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    (hr : d.receivingRadius ≠ 0) {k n : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = z.2.val.degree)
    (hShort : (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η / 4) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U V : HexCoord → K) (hU : ∀ x, ‖U x‖ ≤ η / 4) (hV : ∀ x, ‖V x‖ ≤ η / 4)
    (A : UVNativeFieldEndpoint d.T → ℝ≥0∞) (hProjected : UVSectionS8ShortProjectedActivityCap d η M A) :
    let O := P.O d.i d.y
    let h := uvSmallTupleToField z
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i) d.receivingRadius d.G.sites 0
    let C₀ i j := physicalVacuumNativeSiteImage d.frame O 0
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T j)) 0
    let B C' := physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
    let mass x := firstIntegrationSpatialWeight a x * row x
    let line i j := (vacuumShortQuotientLine d.T mass
      (rgBerezinCoordinateIndex d.T i) (rgBerezinCoordinateIndex d.T j) : ℂ)
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    let K₀ := 4 * Real.exp 4
    let common := (z.2.val.selectedMass 0 line * (ENNReal.ofReal (K₀ ^ (k + z.2.val.degree / 2)) *
      ∏ i, uvShortProjectedActivity η A (h.val.1 i))) / ((k + 1).factorial : ℝ≥0∞)
    (∀ x y, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight d.i.val l * d.G.twist l *
      physicalVacuumNativeSiteImage d.frame O 0 (x + honeycombOffset l) y 0) =
      (if x = y then 1 else 0) + ⟪U x, V y⟫_ℂ) →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ M →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun q => kasteleynSymbol d.i.val q * symbol q - 1)
      (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ A₀ →
    Summable row → (∑' x, row x) ≤ M → Summable mass →
    ‖B C‖ₑ ≤ common ∧ ‖B C - B C₀‖ₑ ≤
      ENNReal.ofReal (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole d.T / 4)) *
        (η⁻¹ + 2 / η ^ 2 * (∑' x, mass x) * K₀)) * common := by
  intro O h C C₀ B row mass line symbol χs K₀ common hPlane hSpec hRest hSum hMass hWeighted
  let j : FiniteVolumeJetIndex Γ[d.T] := ⟨n, fun _ => (jetBlackLabel 0, JetMultiIndex.zero), fun _ => 0⟩
  obtain ⟨lift, hi, hp, hKeep, hlift⟩ := uvSectionS8ShortHistory_exists_projectedLifts d h j σ
    (e.trans (uvSmallTupleToField_degree z).symm) hShort
  have hA i := hProjected (h.val.1 i) (lift i) (hi i) (hp i) (hKeep i)
  exact ⟨uvSectionS8ShortAllocatedIntact_enorm_le_of_projectedCap d hSupport floorRate hShapeCap hcap hr
      z σ e hShort hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η lift hi hp hlift A hSpec hRest hWeighted hA,
    uvSectionS8ShortAllocatedDifference_enorm_le_of_projectedCap d hSupport floorRate hShapeCap hcap hr
      z σ e hShort hy₀ hy₁ hy₂ hη ha hM hA₀ hA₀η U V hU hV lift hi hp hlift A
      hPlane hSpec hRest hSum hMass hWeighted hA⟩

private theorem uvSectionS8ShortComparison_decay_bounds
    (T : RGTorusShape) {a sc : ℝ} (ha : 0 ≤ a) (hsc : 0 ≤ sc) :
    let root := Real.sqrt (sc * (vacuumTreeSystole T / 4))
    let tail := Real.sqrt (sc * (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))
    Real.exp (-(a * Real.sqrt sc) * Real.sqrt (3 * vacuumTreeSystole T / 4)) ≤ Real.exp (-(a * root)) ∧
    Real.exp (-a * tail) ≤ Real.exp (-(a * root)) := by
  intro root tail
  have hsystole := (uvVacuumTreeSystole_pos T).le
  have hroot : Real.sqrt (vacuumTreeSystole T / 4) ≤
      Real.sqrt (3 * vacuumTreeSystole T / 4) := Real.sqrt_le_sqrt (by linarith only [hsystole])
  have hTail : root ≤ tail := by
    apply Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hsc)
    apply (le_div_iff₀ (by positivity)).mpr
    have hs : Real.sqrt 2 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    convert mul_le_mul_of_nonneg_left hs hsystole using 1 <;> ring
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · calc
      _ ≤ -(a * Real.sqrt sc) * Real.sqrt (vacuumTreeSystole T / 4) :=
        mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr (mul_nonneg ha (Real.sqrt_nonneg _)))
      _ = _ := by
        dsimp only [root]
        rw [Real.sqrt_mul hsc]
        ring
  · linarith only [mul_le_mul_of_nonneg_left hTail ha]

private theorem uvSectionS8ShortPinnedOwner_of_mask
    (d : UVSectionS8PhysicalDatum F P β) {k n : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = z.2.val.degree)
    (hShort : (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true) :
    let h := uvSmallTupleToField z
    let p := physicalT3OuterEmittingLabel h.val
      (Fin.cast (e.trans (uvSmallTupleToField_degree z).symm) (σ.symm 0))
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
    momentumNorm (rgIntegerDisplacement owner) ≤ vacuumTreeSystole d.T / 4 := by
  intro h p owner
  change (uvSectionFieldLength F d.hT 0 σ h).any
    (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true at hShort
  obtain ⟨r, hrL, hrlt⟩ : ∃ r, uvSectionFieldLength F d.hT 0 σ h = some r ∧
      r < vacuumTreeSystole d.T / 4 := by
    cases hlen : uvSectionFieldLength F d.hT 0 σ h with
    | none => simp [hlen] at hShort
    | some r => exact ⟨r, rfl, by simpa [hlen] using hShort⟩
  exact uvSectionS8ShortPinnedEmitter_modeDist_le d h σ
    (e.trans (uvSmallTupleToField_degree z).symm) hrL hrlt

/-- The physical fibre comparison using the selected member's projected
activity, signed covariance images, and both normalized receiving columns. -/
theorem uvSectionS8ShortFibrePrice_of_projectedActivityCap
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    {κ a H ρ θ η M A₀ L J bRate cInt cGram : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hH : F.shapeConstant ≤ H) (hshape : rgTorusShapeNorm d.T ≤ H)
    (hChart : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2) (hρ : 0 < ρ)
    (hη : 0 < η) (hM₀ : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η / 4)
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hsc : s.val / 2 ≤ 1)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    {ε : ConditionalRGDegreeParameter} {b' δ Cg Ci' Cg' Cp' : ℝ}
    (hCi' : 0 ≤ Ci') {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U V : HexCoord → K) (hU : ∀ x, ‖U x‖ ≤ η / 4) (hV : ∀ x, ‖V x‖ ≤ η / 4)
    (A : UVNativeFieldEndpoint d.T → ℝ≥0∞) (hProjected : UVSectionS8ShortProjectedActivityCap d η M A) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let sc := s.val / 2
    let ext := P.C.externalMass
    let Aext := 2 * Fintype.card JetLeg * ext
    let K₀ := 4 * Real.exp 4
    let B := (Fintype.card JetLeg : ℝ) * (ext * 2 + ext + J * (ext * (2 * (cInt / S.s0.val)))) +
      (η⁻¹ + (2 / η ^ 2) * L * K₀) * Aext
    let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
    let mass x := firstIntegrationSpatialWeight (a * Real.sqrt sc) x * row x
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    VacuumPlanarMemberInverseReserves S O M →
    JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      bRate S.s0.val cInt cGram →
    VacuumPlanarMemberScaleCaps ε S.s0.val b' ρ δ cInt Cg Ci' Cg' Cp' →
    (∀ f m, ‖lastMode_compensatingJetCoefficient S f m‖ ≤ J) →
    (∀ x y, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight d.i.val l * d.G.twist l *
      physicalVacuumNativeSiteImage d.frame O 0 (x + honeycombOffset l) y 0) =
      (if x = y then 1 else 0) + ⟪U x, V y⟫_ℂ) →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ M →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun q => kasteleynSymbol d.i.val q * symbol q - 1)
      (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ A₀ →
    Summable row → (∑' x, row x) ≤ M → Summable mass → (∑' x, mass x) ≤ L →
    ‖S.y‖ ≤ S.s0.val → 6 * Fintype.card JetLeg * cInt * ‖S.y‖ ≤ 1 / 2 →
    sc ≤ S.s0.val → (a + a) * Real.sqrt sc ≤ bRate * Real.sqrt (S.s0.val / 2) →
    (∃ a', 0 ≤ a' ∧ a' ≤ P.C.externalExponent ∧ 2 * a' ≤ bRate * Real.sqrt S.s0.val ∧
      2 * a * Real.sqrt sc < a') →
    ρ * Real.sqrt sc * max 1 Aext ≤ θ →
    ∃ pin : ∀ k (z : UVSmallTupleCarrier F d.T k), Fin z.2.val.degree,
      UVSectionS8ShortFibrePrice d κ ρ (fun k z => uvSectionS8ShortPinnedPrice mass
        (uvShortProjectedActivity η A) (uvSectionS8ShortSpatialLeg d.T a sc) θ K₀
        (ENNReal.ofReal (B / sc ^ 2 *
          Real.exp (-((a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))))) z (pin k z)) := by
  classical
  intro O S sc ext Aext K₀ B row mass symbol χs hM HN hCaps hComp hPlane hSpec hRest
    hSum hMass hWeighted hWeightedMass hy hSmall hScale hRate hGap hTheta
  have hAllocated {k n : ℕ} (z : UVSmallTupleCarrier F d.T k)
      (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = z.2.val.degree)
      (hShort : (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
        (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true) :=
    uvSectionS8ShortAllocatedPrices_of_projectedActivity d hSupport floorRate hShapeCap hcap hr z σ e hShort
      hy₀ hy₁ hy₂ hη (a := a * Real.sqrt sc) (mul_nonneg ha.le (Real.sqrt_nonneg sc)) hM₀ hA₀ hA₀η
      U V hU hV A hProjected hPlane hSpec hRest hSum hMass hWeighted
  obtain ⟨a', ha', hExt, hRate', hGap⟩ := hGap
  have H0 : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      bRate S.s0.val cInt cGram := HN
  obtain ⟨u', root, free, hu', huW, huB, hR, hNative, hFreeMass, hRootMass⟩ :=
    uvSectionS8ShortReceivers_exists_gauged_of_rate d hr hM H0 HN ha ha' hExt hRate' hSmall hScale hGap
  let u : ℂ := Real.sqrt P.C.scale
  let v := u / u'
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 P.C.scale_pos).ne'
  have hv : v ≠ 0 := div_ne_zero hu hu'
  let principalRoot (p : Fin (Fintype.card X[d.T]) × Fin 2) (α : JetLeg) : ℂ := (if p.2 = 0 then u else u⁻¹) * root p α
  let principalFree (p : Fin (Fintype.card X[d.T]) × Fin 2) (α : JetLeg) (x : Q[d.T]) : ℂ := (if p.2 = 0 then u else u⁻¹) * free p α x
  let R (j : FiniteVolumeJetIndex Γ[d.T]) (p : Fin (Fintype.card X[d.T]) × Fin 2) (q : Fin (j.1 + 2)) : ℂ :=
    Fin.cases (root p (j.2.1 0)) (fun l => free p (j.2.1 l.succ) (j.2.2 l)) q
  let leg := uvSectionS8ShortSpatialLeg d.T a sc
  have hΘ : 0 ≤ θ := (mul_nonneg (mul_nonneg hρ.le (Real.sqrt_nonneg _))
    (zero_le_one.trans (le_max_left _ _))).trans hTheta
  refine uvSectionS8ShortFibrePrice_of_zeroChart d hκ hρ hH hshape hChart hΘ hM₀ hM mass
    (uvShortProjectedActivity η A) leg R hR ?_
  intro k z σ n pin common
  let h := uvSmallTupleToField z
  have hEven : Even z.2.val.degree := uvSmallTupleToField_degree z ▸ physicalT3OuterEmittedDegree_even h.val
  have e : n + 2 = z.2.val.degree := by
    obtain ⟨q, hq⟩ := hEven
    have hpos := z.2.property
    dsimp only [n]
    omega
  let p := physicalT3OuterEmittingLabel h.val
    (Fin.cast (e.trans (uvSmallTupleToField_degree z).symm) (σ.symm 0))
  let C₀ i j := physicalVacuumNativeSiteImage d.frame O 0
    (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T j)) 0
  let rootSystole := Real.sqrt (sc * (vacuumTreeSystole d.T / 4))
  let defectCap := (Fintype.card JetLeg : ℝ) *
    (ext * 2 + ext + J * (ext * (2 * (cInt / S.s0.val))))
  let covarianceCap := η⁻¹ + (2 / η ^ 2) * L * K₀
  have hExt₀ : 0 ≤ ext := P.C.externalMass_pos.le
  have hRateExt : (a + a) * Real.sqrt sc ≤ P.C.externalExponent := by
    calc
      _ = 2 * a * Real.sqrt sc := by ring
      _ ≤ _ := hGap.le.trans hExt
  have hCovCap : 0 ≤ covarianceCap := by dsimp only [covarianceCap, K₀]; positivity
  have hDefCap : 0 ≤ defectCap := by
    have h₁ := HN.line_pos
    have h₂ := S.s0.property
    dsimp only [defectCap]
    positivity
  have hPinCap : 0 ≤ Aext := by dsimp only [Aext]; positivity
  refine uvSectionS8ShortPermutation_zeroChart_enorm_le_of_comparisons d hρ C₀ R z σ hu hv
    principalRoot principalFree (le_max_left _ _) hDefCap hCovCap hPinCap
    (Real.exp_nonneg (-(a * rootSystole))) hTheta common (leg (z.2.val.emitter pin).2)
    (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ (fun p => (hFreeMass p).trans (le_max_right _ _))
    (e.trans (uvSmallTupleToField_degree z).symm) ?_
  · intro p α x
    simpa only [principalFree, v, u, mul_div_assoc] using hNative p α x
  · intro hShort
    have hAllocatedAt := hAllocated z σ e hShort
    have hCovConst : η⁻¹ + 2 / η ^ 2 * (∑' x, mass x) * K₀ ≤ covarianceCap := by
      dsimp only [covarianceCap]
      have hFactor : 0 ≤ 2 / η ^ 2 := div_nonneg (by norm_num) (sq_nonneg η)
      have hK₀ : 0 ≤ K₀ := mul_nonneg (by norm_num) (Real.exp_nonneg _)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWeightedMass hFactor) hK₀)
    have hOwner := uvSectionS8ShortPinnedOwner_of_mask d z σ e hShort
    have hPins := uvSectionS8ShortRootPrices_le_of_memberCaps d hr hM HN hCaps hCi' ha.le ha.le hJ hsc
      rfl hy hRate hRateExt p hu' (root p)
      (fun α => hR ⟨0, fun _ => α, fun _ => 0⟩ p 0) huW.symm huB.symm hComp hOwner (hRootMass p)
    have hLeg := uvSectionS8ShortSpatialLeg_emitter z σ e a sc
    have hDecay := uvSectionS8ShortComparison_decay_bounds d.T ha.le (half_pos s.property).le
    have hmass₀ : 0 ≤ ∑' x, mass x :=
      tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hCovPrice : Real.exp (-(a * Real.sqrt sc) * Real.sqrt (3 * vacuumTreeSystole d.T / 4)) *
          (η⁻¹ + 2 / η ^ 2 * (∑' x, mass x) * K₀) ≤
        covarianceCap * Real.exp (-(a * rootSystole)) :=
      (mul_le_mul hDecay.1 hCovConst (by positivity) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
    refine ⟨hAllocatedAt.1, hAllocatedAt.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCovPrice) le_rfl), ?_, ?_⟩
    · refine (ENNReal.ofReal_le_ofReal hPins.1).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hDefCap (Real.exp_nonneg _))]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDecay.2 hDefCap))
        hLeg.symm.le
    · refine (ENNReal.ofReal_le_ofReal hPins.2).trans_eq ?_
      rw [ENNReal.ofReal_mul hPinCap]
      exact congrArg (fun x => ENNReal.ofReal Aext * x) hLeg.symm

end TiltedIsing.Impl.RG.Packet3

