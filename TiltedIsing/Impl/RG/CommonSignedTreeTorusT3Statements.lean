-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTerms
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSuppliedPlanarBaseline
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBulkBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCarryBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCountedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffAnalytic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitJointEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingPressure
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusWindingRelevance

/-! # T3 statement candidates for the scalar and mixed winding estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal Topology

noncomputable section

/-- The successor relation, on the actual corrected bulk endpoint.
The formula agrees with the `referenceAdvance` with
`physicalT2ReferenceScalar`. -/
@[expose] def PhysicalT3ReferenceHistory (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) : Prop :=
  let C := physicalKernelChart A false
  let D := physicalNativeShellChart A
  u 0 = (fun _ => (jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0)), 0), V) ∧
  ∀ j,
    let h := (u j).1
    let quartic k := if hk : k ≤ j then (h ⟨k, Nat.lt_succ_of_le hk⟩).1.2.2 else 0
    let ratio k := if hk : k ≤ j then (h ⟨k, Nat.lt_succ_of_le hk⟩).2 else 0
    let L := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory quartic)
      (.zero D.shell.p) ratio true j
    let z := (L.localReadout (infraredScale D.shell (j+1))).slope 0 0 / C.unitJet 0 0
    let B := C.step h (u j).2
    let r := B.localReadout (infraredScale D.shell (j+1))
    let h' := Fin.snoc h ((r.nu, r.slope - z • C.unitJet, r.quartic / (1+z)^2), z)
    u (j+1) = (h', C.next h' B)

/-- The regular finite moment prior to division by a vacuum. The 
kinetic subtraction and the generator rescaling are the ones used by
the second model moment. Shell zero uses the original UV moment. -/
@[expose] def physicalT3RegularMoment {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (Z : Algebra G.modes) : ℕ → Algebra G.modes
  | 0 => Z
  | 1 => physicalTorusFirstShellMoment G A ((u 0).1 0).1 Z
  | j+2 =>
    let D := physicalNativeShellChart A
    let h := (u (j+1)).1
    let z := KernelChart.z h
    let q i := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist D) (G.grid i)
    let a i := -z * linearDispersion A.shell (G.grid i).1 (q i)
    let R := ExteriorAlgebra.map (diracScalarGeneratorMap ((1+z)^(-(1/2 : ℂ))) id id)
      (physicalT3RegularMoment G A u Z (j+1) * bilinearExp G.modes (Matrix.diagonal a))
    finiteVolumeShellMoment (physicalTorusGridMatrix G A (j+1) h) LinearMap.id
      (G.projection D (j+2)) R

/-- The vacuum clauses consumed from the 
`physicalT2_twoShell_on_admissibleMember`, at a supplied chart and endpoint.
Here the radius is already restricted to the finite-source ball. -/
@[expose] def PhysicalT3TwoShellVacuaAt {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge} (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (R : ℝ) : Prop :=
  (∀ j < 2, ‖KernelChart.z (u (j+1)).1‖ ≤ 1/96) ∧
  ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R →
    ∀ j ≤ 2, grassmannScalarPart G.modes (physicalT3RegularMoment G A u (Z X) j) ≠ 0

/-- The centered momentum of a native grid index in its own flavour. -/
@[expose] def physicalT3NativeMomentum {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (i : Fin G.modes) : ℝ × ℝ :=
  finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist (physicalNativeShellChart A)) (G.grid i)

/-- The nearest native grid index in each flavour uses the product
norm of the centered displacement, with ties resolved by the least index.
This is the Fourier-torus metric used for the deleted determinant. -/
@[expose] def IsPhysicalT3Nearest {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (selected : Fin 2 → Fin G.modes) : Prop :=
  let q := physicalT3NativeMomentum G A
  (∀ w, (G.grid (selected w)).1 = w) ∧
  ∀ i, let k := selected (G.grid i).1
    ‖q k‖ ≤ ‖q i‖ ∧ (‖q k‖ = ‖q i‖ → k ≤ i)

/-- See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Choose the stop at the common infrared scale and retain
both nearest modes. Their rows and columns in every regular contraction
are zero. The plateau is for the native cutoff at the input to the
terminal integration. -/
@[expose] def PhysicalT3TerminalGeometry {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi : ℝ) : Prop :=
  let D := physicalNativeShellChart A
  let q := physicalT3NativeMomentum G A
  2 ≤ J ∧ lo ≤ (T.scale : ℝ) * infraredScale D.shell J ∧
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi ∧
  IsPhysicalT3Nearest G A selected ∧
  (∀ w, nativeAdaptedInfraredCutoff A J (q (selected w)) = 1) ∧
  ∀ j < J, ∀ w i, physicalTorusGridMatrix G A j (u j).1 (selected w) i = 0 ∧
    physicalTorusGridMatrix G A j (u j).1 i (selected w) = 0

/-- The remaining inverse-covariance numerator in the incoming
physical fields at the stop. This is evaluated as a quadratic
coefficient at a selected mode, where the remaining cutoff is one. -/
@[expose] def physicalT3TerminalDenominator {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (J : ℕ) (h : Hist J) (i : Fin G.modes) : ℂ :=
  let D := physicalNativeShellChart A
  let w := (G.grid i).1
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist D) (G.grid i)
  let L := linearDispersion A.shell w q
  let Z := criticalComplexCumulativeNormalization (physicalShellRatio h) (J-1)
  (1+KernelChart.z h * (nativeAdaptedInfraredCutoff A J q : ℂ)) * L +
    (localDispersion A.shell w q - L) / Z

/-- The terminal Gaussian integrates only the unselected active modes.
Selected modes, including singular ones, have zero contraction. -/
@[expose] def physicalT3TerminalCovariance {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (J : ℕ) (h : Hist J) (selected : Fin 2 → Fin G.modes) :
    Matrix (Fin G.modes) (Fin G.modes) ℂ :=
  let D := physicalNativeShellChart A
  let q i := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist D) (G.grid i)
  Matrix.diagonal fun i =>
    if i ∈ Finset.univ.image selected ∨ nativeAdaptedInfraredCutoff A J (q i) = 0 then 0
    else (1+KernelChart.z h) * (nativeAdaptedInfraredCutoff A J (q i) : ℂ) /
      physicalT3TerminalDenominator G A J h i

/-- The four-variable polynomial entering the final unnormalized
Berezin integral. The selected eigenvalues only multiply field
bilinears. The regular vacuum factors belong to the unnormalized input
moment; the unselected Gaussian determinant is a separate scalar
factor. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] def physicalT3TerminalPolynomial {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (J : ℕ) (h : Hist J) (selected : Fin 2 → Fin G.modes) (Y : Algebra G.modes) : Algebra 2 :=
  let D := physicalNativeShellChart A
  let z := KernelChart.z h
  let q i := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist D) (G.grid i)
  let a i := -z * linearDispersion A.shell (G.grid i).1 (q i)
  let R := ExteriorAlgebra.map (diracScalarGeneratorMap ((1+z)^(-(1/2 : ℂ))) id id)
    (Y * bilinearExp G.modes (Matrix.diagonal a))
  let label (i : Fin G.modes) : Fin 2 := if i = selected 0 then 0 else 1
  let keep := (gaussianGeneratorMap label label).comp
    (finiteVolumeActiveModeProjection (Finset.univ.image selected))
  let terminal := finiteVolumeShellMoment (physicalT3TerminalCovariance G A J h selected)
    LinearMap.id keep R
  terminal * bilinearExp 2
    (Matrix.diagonal fun w => physicalT3TerminalDenominator G A J h (selected w) / (1+z))

/-- S for one regular shell. The logarithm is of the relative interacting
vacuum ratio, based at zero source. The plane coefficient uses the same
ordered word at its fixed positions. -/
@[expose] def PhysicalT3ScalarAt {d : ℕ} {E : Finset CoefficientRgEdge}
    (Y M : CoefficientRgFiniteSource E → Algebra d)
    (D : KernelChart) {j : ℕ} (u : KernelState D j) (U : SourceWord → Raw)
    (N C c κ : ℝ) : Prop :=
  let aug := grassmannScalarPart d
  let r X := aug (M X) / aug (Y X)
  (∀ᶠ X in 𝓝 (0 : CoefficientRgFiniteSource E), aug (Y X) ≠ 0 ∧ aug (M X) ≠ 0) ∧
  AnalyticAt ℂ (fun X => Complex.log (r X / r 0)) 0 ∧
  ∀ (m : ℕ) (word : Fin (m+1) → E),
    ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (r X / r 0)) word -
      connectedScalar (D.pair u.1) U (List.ofFn (Subtype.val ∘ word))‖ ≤
      C^(m+1) * (2 : ℝ)^(-κ * (j : ℝ)) *
        Real.exp (-c * Real.sqrt (N * infraredScale D.shell j))

/-- The fixed-word, unpinned coefficient sum of Corollary 5.35 [`cor:infrared-torus`]. It uses the
derivative factor of `sourceRGRawSourceWeight` with its degree and
engineering factors removed. In degree two it is the unweighted
(`κ = 0`) `sourceBilinearMass` after translating the source to the origin. -/
@[expose] def physicalT3PositionMass (s : ℝ) {n : ℕ}
    (K : (Fin n → JetLeg) → (Fin n → Pt) → ℂ) : ENNReal :=
  ∑' a : Fin n → JetLeg, ∑' x : Fin n → Pt,
    ENNReal.ofReal (s ^ jetWordOrder a) * ‖K a x‖ₑ

/-- M for one regular shell. The spatial representatives are required to
give the full finite coefficient and its signed difference from sampled
bulk, on every coordinate of the appropriate degree. The target for
the difference keeps the winding factor. The full finite bound is
also recorded, as in the manuscript's displayed mixed estimate. -/
@[expose] def PhysicalT3MixedAt {d : ℕ} {E : Finset CoefficientRgEdge}
    (F : GridModes d) (M : CoefficientRgFiniteSource E → Algebra d)
    (D : KernelChart) {j : ℕ} (u : KernelState D j) (U : SourceWord → Raw)
    (ζ : ℂ) (N C c κ : ℝ) : Prop :=
  let aug := grassmannScalarPart d
  let scale := ExteriorAlgebra.map (diracScalarGeneratorMap (ζ^(-(1/2 : ℂ))) id id)
  let V X := scale (finiteVolumeConnectedInteraction ((aug (M X))⁻¹ • M X))
  let s := infraredScale D.shell j
  ∀ (m : ℕ) (word : Fin (m+1) → E) (n : ℕ), (n = 2 ∨ n = 4) →
    let B X := scale (F.sourceValue (m+1) (j+1) E X (orderedField (D.pair u.1) U))
    ∃ K Δ : (Fin n → JetLeg) → (Fin n → Pt) → ℂ,
      physicalT3PositionMass s K ≤ ENNReal.ofReal (C^(m+1+n) * s^(κ-(n : ℝ)/2)) ∧
      physicalT3PositionMass s Δ ≤ ENNReal.ofReal
        (C^(m+1+n) * s^(κ-(n : ℝ)/2) * Real.exp (-c * Real.sqrt (N*s))) ∧
      ∀ I : Finset (Fin (2*d)), I.card = n →
        let coord := (monomialBasis d).coord I
        AnalyticAt ℂ (fun X => coord (V X)) 0 ∧
        coord (F.source (j+1) (sourceRGRawSector K)) =
          coefficientRgSourceTaylorReadout (fun X => coord (V X)) word ∧
        coord (F.source (j+1) (sourceRGRawSector Δ)) =
          coefficientRgSourceTaylorReadout (fun X => coord (V X - B X)) word

end
end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Classical Dimers Filter Grassmann Lozenge Transfer Packet3
open scoped Classical ENNReal Topology

local instance t3StatementFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Statement candidate for S and M on one physical member. The three
inputs and admissibility precede the common choice. The T1 field
rows and their supplied planar baseline, and the T2 two-shell vacuum
clauses, are named dependencies at that member. -/
@[expose] def PhysicalT3Winding_of_fieldRows_and_twoShell
    (family : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (E : Finset CoefficientRgEdge) (H lo : ℝ) : Prop :=
  Admissible family → FreeLiquidLawExistenceInput → HoneycombTorusParitySignInput →
  WeightedBulkLocalStatisticsInput →
  0 < H → 0 < lo →
  ∃ support > (0 : ℝ), ∃ (ε : ConditionalRGDegreeParameter)
    (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b)
    (a : {x : ℝ // 0 < x}) (R C c hi R₁ C₁ c₁ : ℝ),
    0 < R ∧ 1 ≤ C ∧ 0 < c ∧ lo ≤ hi ∧ 0 < R₁ ∧ 0 < C₁ ∧ 0 < c₁ ∧ R ≤ R₁ ∧
    ∀ᶠ β : ℝ in atTop, let D := family.D.slice β
      ∃ (hβ : β ∈ D.betaRange) (N₀ : ℕ), ∀ (ξ : family.K) (i : W.weights),
      let hξ := coefficientRgSlopeMemSlice family.range ξ.property β
      let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ.val hξ)
      let cdeg : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      ∀ (T : RGTorusShape) (hT : T ∈ D.tori), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (G : CoefficientRgSampledPhysicalGrid T), G.twist 0 = 1 →
        ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
        (r : ℝ), r ≠ 0 →
      let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
      let O := P.O i z
      let A := movingNativeChart O
      let D₀ := physicalKernelChart A false
      let F := physicalKernelGrid G A
      let Z := physicalTorusCompensatedUVPolynomial D β ξ.val hT G S O (P.cut i) r G.sites E
      ∀ (sites : ℕ ≃ HexCoord),
      ∃ (hp : ∀ v w, v ≠ w →
        2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p v) (O.shell.p w))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
          (P.packing i) 1 sites z) a cdeg ≠ ⊤),
      let I := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i)
        z sites a cdeg (movingNativeScale O.shell.dStar) O.shell.p hp hK
      let V₀ := coefficientRgCompensatedInitialInteraction I.toJetKernel s.val z.val
      let V := physicalNativeUVBulkKernel O V₀
      let U₀ : SourceWord → Raw := fun word => match word with
        | [] => V₀.value
        | e :: es => firstStepOrderedSourceEndpoint
            (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites z) O.shell.p (e,es)
      let R₀ (word : PosWord) := physicalNativeUVBulkSource O U₀ (word.1 :: word.2)
      ∃ (u : (j : ℕ) → KernelState D₀ j) (J : ℕ) (selected : Fin 2 → Fin G.modes),
        PhysicalT3ReferenceHistory A V u ∧ PhysicalT3TerminalGeometry G A u selected J lo hi ∧
        PhysicalFieldSplitRowsAt D β ξ.val hT G (P.cut i) S O r E R₁ C₁ c₁ (s.val/2) ∧
        PhysicalT3TwoShellVacuaAt G A u Z R ∧
        (∀ j < J, lo ≤ (T.scale : ℝ) * infraredScale D₀.shell j →
          let src := D₀.measuredSource u R₀ (fun _ _ _ => 0) j
          let U := D₀.sourceInput (u j) src.1 src.2
          let Y k X := physicalT3RegularMoment G A u (Z X) k
          1+KernelChart.z (u (j+1)).1 ≠ 0 ∧
          PhysicalT3ScalarAt (Y j) (Y (j+1)) D₀ (u j) U T.scale C c (1/2) ∧
          ((∀ e : E, PhysicalFieldSuppliedPlanarBaseline D β ξ.val hT G S e Q P i hS a cdeg) →
            PhysicalT3MixedAt F (Y (j+1)) D₀ (u j) U (1+KernelChart.z (u (j+1)).1)
              T.scale C c (1/2)))

end TiltedIsing.Impl.RG.Weak51

