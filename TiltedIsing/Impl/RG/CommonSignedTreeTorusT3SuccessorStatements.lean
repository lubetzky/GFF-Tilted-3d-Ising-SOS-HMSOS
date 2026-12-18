-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2GridAbsorption
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve

/-! # Regular physical prefixes and their successor contract -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal Topology

local instance physicalT3SuccessorFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

namespace PhysicalT3Successor

noncomputable section

variable {T : RGTorusShape} {E : Finset CoefficientRgEdge}
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p)

/-- The shifted-grid momentum in the coordinates of its Fermi patch. -/
def momentum (i : Fin G.modes) : ℝ × ℝ :=
  finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist (physicalNativeShellChart A)) (G.grid i)

/-- Incoming field conversion on the original shifted-grid algebra. -/
def fieldMap (k : ℕ) : Algebra G.modes →ₐ[ℂ] Algebra G.modes :=
  ExteriorAlgebra.map (diracScalarGeneratorMap
    ((1 + KernelChart.z (PhysicalT2BulkHistory.state A V k).1) ^ (-(1/2 : ℂ))) id id)

/-- The reference kinetic jet with the sign used before incoming field
conversion (§5.4.1 [`sec:infrared-scales`]). -/
def kineticSubtraction (k : ℕ) : Matrix (Fin G.modes) (Fin G.modes) ℂ :=
  Matrix.diagonal fun i => -KernelChart.z (PhysicalT2BulkHistory.state A V k).1 *
    linearDispersion A.shell (G.grid i).1 (momentum G A i)

/-- Unnormalized shell moment, before the next kinetic subtraction and
field conversion. Depth zero is the compensated UV polynomial. -/
def moment (Z : CoefficientRgFiniteSource E → Algebra G.modes) :
    ℕ → CoefficientRgFiniteSource E → Algebra G.modes
  | 0 => Z
  | k+1 => fun X =>
    let Y := moment Z k X
    let Y₀ := if k = 0 then Y else
      fieldMap G A V k (Y * bilinearExp G.modes (kineticSubtraction G A V k))
    finiteVolumeShellMoment (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1)
      LinearMap.id (G.projection (physicalNativeShellChart A) (k+1)) Y₀

/-- Augmentation-normalized connected polynomial on the same grid. -/
def connected (Y : Algebra G.modes) : Algebra G.modes :=
  finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)

/-- Ordered input in the current shell units (§5.5.1 [`sec:bulk-sources`]). -/
def sourceInput (K : PosWord → Raw) (k : ℕ) : SourceWord → Raw :=
  let C := physicalKernelChart A false
  let h := PhysicalT2BulkHistory.state A V
  let carry := C.measuredSource h K (fun _ _ _ => 0) k
  C.sourceInput (h k) carry.1 carry.2

/-- Absolute mass of the outgoing ordered bulk rows over roots,
relative source images, and all emitted positions. -/
def SourceRows (K : PosWord → Raw) (k : ℕ) : Prop :=
  let C := physicalKernelChart A false
  let F := physicalKernelGrid G A
  ∀ l (e : Fin (l+1) → E),
    let Y := (i : Fin l) → {f : CoefficientRgEdge //
      f.2 = (e i.succ).val.2 ∧ anchor f - anchor (e i.succ).val ∈ F.period}
    ∀ d (a : Fin (d+2) → JetLeg),
      Summable (fun u : (OrderedFieldRoot × Y) × (Fin (d+2) → Pt) =>
        ‖orderedFieldRoot (C.pair (PhysicalT2BulkHistory.state A V k).1) (sourceInput A V K k)
          ((e 0).val :: List.ofFn (fun i => (u.1.2 i).val)) u.1.1 (d+2) a u.2‖)

/-- Bulk polynomial on the exact nonzero-cutoff projection. -/
def bulk (K : PosWord → Raw) (m : ℕ) :
    ℕ → CoefficientRgFiniteSource E → Algebra G.modes
  | 0 => fun X =>
    let F := physicalKernelGrid G A
    ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
      (F.bulk 0 V + F.periodizedSourceValue m 0 E X (sourceInput A V K 0))
  | k+1 => fun X =>
    let F := physicalKernelGrid G A
    let C := physicalKernelChart A false
    let U := orderedField (C.pair (PhysicalT2BulkHistory.state A V k).1) (sourceInput A V K k)
    ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) (k+1))
      (F.bulk (k+1) (PhysicalT2BulkHistory.raw A V k) + F.periodizedSourceValue m (k+1) E X U)

/-- Finite connected contraction onto the actual surviving modes. -/
def shellOutput (k : ℕ) (W : Algebra G.modes) : Algebra G.modes × ℂ :=
  finiteOutput (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1)
    LinearMap.id (G.projection (physicalNativeShellChart A) (k+1)) W

/-- The bulk contribution to the finite input, with the same kinetic
subtraction used in the finite moment. -/
def preparedBulk (K : PosWord → Raw) (m k : ℕ) (X : CoefficientRgFiniteSource E) :
    Algebra G.modes :=
  let B := bulk G A V K m k X
  if k = 0 then B else
    fieldMap G A V k (B + bilinearForm G.modes (kineticSubtraction G A V k))

/-- Linear transport of the finite defect into the incoming units. -/
def preparedDefect (k : ℕ) (δ : Algebra G.modes) : Algebra G.modes :=
  if k = 0 then δ else fieldMap G A V k δ

/-- The finite T2 reconstruction update, using the response to the
transported incoming defect and the finite bulk-step discrepancy. -/
def defect (K : PosWord → Raw) (Z : CoefficientRgFiniteSource E → Algebra G.modes) (m : ℕ) :
    ℕ → CoefficientRgFiniteSource E → Algebra G.modes
  | 0 => fun X => connected G (Z X) - bulk G A V K m 0 X
  | k+1 => fun X =>
    let B := preparedBulk G A V K m k X
    let W := B + preparedDefect G A V k (defect K Z m k X)
    ((shellOutput G A V k W).1 - (shellOutput G A V k B).1) +
      ((shellOutput G A V k B).1 - bulk G A V K m (k+1) X)

/-- The ratio of outgoing and incoming unnormalized augmentations. -/
def augmentationRatio (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) : ℂ :=
  grassmannScalarPart G.modes (moment G A V Z (k+1) X) /
    grassmannScalarPart G.modes (moment G A V Z k X)

/-- Equality of the physical bulk kernel and the sampled integrated
action on the adapted slow carrier at this depth. -/
def SlowQuotientAt (k : ℕ) : Prop :=
  let D := physicalNativeShellChart A
  let g := PhysicalT2BulkHistory.shells A V
  let H := PhysicalT2BulkHistory.prescription A V
  let B := PhysicalT2BulkHistory.normalized A V k
  Quotient.mk (sourceRGActionSetoid D k) B = coefficientRgSampledIntegratedAction D g H V k

/-- Equality of slow actions and the enclosing circle identity used
when passing to the next shell. -/
def ActionAt (k : ℕ) : Prop :=
  let D := physicalNativeShellChart A
  let g := PhysicalT2BulkHistory.shells A V
  let H := PhysicalT2BulkHistory.prescription A V
  let B := PhysicalT2BulkHistory.normalized A V k
  B.LowEquivalent (jetEnlargedSamplingRadius D k) (coefficientRgSampledIntegratedKernel D g H V k) ∧
    SlowQuotientAt A V k

/-- The shell multiplier, causal normalization, stored local, single
field conversion, and beta increment (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
def FieldUnitsAt (k : ℕ) : Prop :=
  let C := physicalKernelChart A false
  let D := physicalNativeShellChart A
  let u := PhysicalT2BulkHistory.state A V k
  let u' := PhysicalT2BulkHistory.state A V (k+1)
  let z := KernelChart.z u.1
  let z' := KernelChart.z u'.1
  let Z := criticalComplexCumulativeNormalization (physicalShellRatio u.1) (k-1)
  let B := PhysicalT2BulkHistory.raw A V k
  let s := infraredScale D.shell (k+1)
  let l := B.localReadout s
  let Q : JetLocalCoefficients := ⟨fun w => l.nu w / (1+z'),
    fun w a => (l.slope w a - z' * C.unitJet w a) / (1+z'), l.quartic / (1+z')^2⟩
  let lref := physicalT2ExtendPrefix (quarticPrefix u.1)
  let zref := physicalT2ExtendPrefix (ratioPrefix u.1)
  let Bref := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory lref)
    (.zero D.shell.p) zref true k
  (∀ w q, let L := linearDispersion A.shell w q
    let Ecurv := localDispersion A.shell w q - L
    C.mult k u.1 w q = (1+z) * ((nativeAdaptedInfraredShell A k q : ℂ) /
      ((1+z*(nativeAdaptedInfraredCutoff A k q : ℂ))*L + Ecurv/Z))) ∧
  z' = physicalT2ReferenceScalar A k (quarticPrefix u.1) (ratioPrefix u.1) ∧
  (∀ w a, (Bref.localReadout s).slope w a = z' * C.unitJet w a) ∧
  (u'.1 (Fin.last (k+1))).1 =
    (l.nu, fun w a => l.slope w a - z' * C.unitJet w a, l.quartic / (1+z')^2) ∧
  C.input u'.1 u'.2 =
    (JetKernel.localize C.p s Q).add ((C.rem (k+1) B).normalize (1+z')) ∧
  (u'.1 (Fin.last (k+1))).1.2.2 - (u.1 (Fin.last k)).1.2.2 =
    l.quartic / (1+z')^2 - (u.1 (Fin.last k)).1.2.2

/-- Outgoing unnormalized Gaussian absorption on the regular retained
carrier with the selected indices deleted (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
def GaussianAt (selected : Fin 2 → Fin G.modes) (k : ℕ) : Prop :=
  let F := physicalKernelGrid G A
  let S := physicalT2RegularModes F selected (k+1)
  let M := S.image (fun i => ((G.grid i).1, momentum G A i))
  let h := (PhysicalT2BulkHistory.state A V (k+1)).1
  let z := physicalShellRatio h (k+1)
  let Zj := criticalComplexCumulativeNormalization (physicalShellRatio h) k
  ∃ enum : Fin S.card ≃ M, ∀ J : Algebra S.card,
    let q i := (enum i).val.2
    let w i := (enum i).val.1
    let L i := linearDispersion A.shell (w i) (q i)
    let Ecurv i := localDispersion A.shell (w i) (q i) - L i
    let χ i := (nativeAdaptedInfraredCutoff A (k+1) (q i) : ℂ)
    let K₀ := movingSlowQuadraticKernel (fun i => L i + Ecurv i / Zj) χ
    let K₁ := movingSlowQuadraticKernel (fun i => (1+z*χ i)*L i + Ecurv i / Zj) χ
    let J₀ := J * bilinearExp S.card (movingSlowJetKernel (fun i => z * L i))
    berezin S.card (J₀ * bilinearExp S.card K₀) =
      berezin S.card (J * bilinearExp S.card K₁) ∧
    K₀.det ≠ 0 ∧ K₁.det ≠ 0 ∧
    K₁.det / K₀.det = physicalKineticGaussianFactor A (k+1) z Zj M ∧
    movingSlowGaussianDensity K₀ J₀ =
      physicalKineticGaussianFactor A (k+1) z Zj M * movingSlowGaussianDensity K₁ J

/-- Phased bulk readout, source-anchored localization, and finite
reconstruction for every ordered word on the actual projection. -/
def OrderedAt (K : PosWord → Raw) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) : Prop :=
  let C := physicalKernelChart A false
  let F := physicalKernelGrid G A
  let u := PhysicalT2BulkHistory.state A V k
  let U := sourceInput A V K k
  let W := orderedField (C.pair u.1) U
  SourceRows (E := E) G A V K k ∧
  (∀ m X, F.sourceValue m (k+1) E X W = F.periodizedSourceValue m (k+1) E X W) ∧
  (∀ e, bilinear e (C.sourceR (k+1) e (W [e])) =
    sourceBilinearF54Remainder (physicalNativeShellChart A) (k+1) (bilinear e (W [e]))) ∧
  ∀ m (word : Fin m → E) (I : Finset (Fin (2*G.modes))),
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (bulk G A V K m (k+1) X + defect G A V K Z m (k+1) X)) word =
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (connected G (moment G A V Z (k+1) X))) word

/-- The analytic lift of the normalized interacting ratio, fixed to
zero at the origin, on the common source ball. -/
def BasedLogAt (Z : CoefficientRgFiniteSource E → Algebra G.modes) (r : ℝ) (k : ℕ) : Prop :=
  let u := augmentationRatio G A V Z k
  ∃ L : CoefficientRgFiniteSource E → ℂ, AnalyticOnNhd ℂ L (Metric.ball 0 r) ∧ L 0 = 0 ∧
    ∀ X ∈ Metric.ball 0 r, Complex.exp (L X) = u X / u 0

/-- The numerical smallness and marked input budgets in the incoming
shell, before any outgoing contraction or vacuum division. -/
def IncomingBudget (K : PosWord → Raw) (κ ρ c₁ cΓ η ε : ℝ) (k : ℕ) : Prop :=
  let D := physicalNativeShellChart A
  let h := (PhysicalT2BulkHistory.state A V k).1
  let g := PhysicalT2BulkHistory.shells A V
  let H := PhysicalT2BulkHistory.prescription A V
  (∀ i, ‖(h i).2‖ ≤ η ∧ ‖(h i).1.2.2‖ ≤ ε) ∧
  let t := infraredScale D.shell k
  let U := sourceInput A V K k
  (PhysicalT2BulkHistory.normalized A V k).FiniteAt κ ρ t ∧
  (coefficientRgSampledIntegratedKernel D g H V k).FiniteAt κ ρ t ∧
  (∃ x : ℝ, 0 ≤ x ∧ 2*(c₁/cΓ)*x < 1 ∧
    (PhysicalT2BulkHistory.input A V k).normAt κ ρ t ≤ ENNReal.ofReal x ∧
    (sourceRGSampledSourceFreeInput D g H V k).normAt κ ρ t ≤ ENNReal.ofReal x ∧
    (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ t z) < x) ∧
  ∀ m (typ : Fin m → Fin 3), Summable (correctionSectorRow U typ κ ρ t)

end
end PhysicalT3Successor

open PhysicalT3Successor

/-- The dictionary through depth j, with completed contractions at
shell indices k < j. T2 supplies the first and second positive depths
using shell indices zero and one. -/
structure RegularPrefix {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (selected : Fin 2 → Fin G.modes)
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (r : ℝ) (j : ℕ) : Prop where
  slowAction : ∀ k ≤ j, SlowQuotientAt A V k
  fieldUnits : ∀ k < j, FieldUnitsAt A V k
  ordered : ∀ k < j, OrderedAt G A V K Z k
  gaussian : ∀ k < j, GaussianAt G A V selected k
  vacuum : ∀ k ≤ j, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
    grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0
  interacting : ∀ k < j, ∀ m (X : CoefficientRgFiniteSource E), ‖X‖ ≤ r →
    (shellOutput G A V k (preparedBulk G A V K m k X +
      preparedDefect G A V k (defect G A V K Z m k X))).2 = augmentationRatio G A V Z k X
  basedLog : ∀ k < j, BasedLogAt G A V Z r k

/-- The regular successor on the supplied member. The stop
keeps the two selected indices in the plateau (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
def PhysicalT3SuccessorOnSuppliedMember
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (E : Finset CoefficientRgEdge)
    (support H₀ cstar : ℝ) : Prop :=
  Admissible F → FreeLiquidLawExistenceInput → HoneycombTorusParitySignInput →
  0 < support → 0 < H₀ → 0 < cstar →
  ∃ (cap bCap κOut κ ρ c₁ cΓ η ε : ℝ) (εOut : ConditionalRGDegreeParameter),
    0 < cap ∧ 0 < bCap ∧ 0 < κOut ∧ 0 < κ ∧ 0 < ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧
    0 < η ∧ 0 < ε ∧
    ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b)
      (_pressure : VacuumPacketOneOuterPressure P εOut), s.val ≤ cap → b ≤ bCap →
    ∀ (a : {x : ℝ // 0 < x}) (B q : ℝ), 0 ≤ B → 0 < q → 2*κOut*Real.sqrt s.val < a.val →
    ∀ (σ : ℝ≥0) (Bm : ℝ≥0∞), 0 < σ → Bm < ⊤ →
    ∃ R > 0, ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      β ∈ D.betaRange ∧ ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter s.val b)
        (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        let c : {x : ℝ // 0 < x} := ⟨16/εOut.val, div_pos (by norm_num) εOut.property.1⟩
        let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
        firstBulkSourceMarkedNorm w a c 0 ≤ ENNReal.ofReal (B*Real.exp (-q*Real.rpow β (2/5))) →
        firstBulkSourceMarkedNorm w a c σ ≤ Bm →
        ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
        let O := P.O i y
        let A := movingNativeChart O
        let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
        let K : PosWord → Raw := fun e => physicalT2CorrectedSource Q P i y sites a c hw (e.1::e.2)
        (P.cut i).profile = firstParametersProfile ∧
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), rgTorusShapeNorm T ≤ H₀ → N ≤ T.scale →
        ∀ (G : CoefficientRgSampledPhysicalGrid T), G.twist 0 = 1 →
          ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (S : LastModeMovingCoordinates T G.twist),
          (⟨S.family,S.member⟩ : Σ F : DressedDispersionSourceFastFamily,
            DressedSourceParameter F.s₀.val F.bStar) = ⟨P.fast i,y⟩ →
        ∀ (r : ℝ), r ≠ 0 →
        ∀ (selected : Fin 2 → Fin G.modes), (physicalKernelGrid G A).IsPhysicalT2Nearest selected →
        ∀ J : ℕ, (∀ u, nativeAdaptedInfraredCutoff A J (momentum G A (selected u)) = 1) →
        ∀ j < J, cstar ≤ (T.scale : ℝ)*infraredScale A.shell j →
          let Z := physicalTorusCompensatedUVPolynomial D β ξ.val hT G S O (P.cut i) r G.sites E
          let R₀ := R/(E.card+1)
          (∀ k ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε k) →
          RegularPrefix G A V K selected Z R₀ j →
          RegularPrefix G A V K selected Z R₀ (j+1)

end TiltedIsing.Impl.RG.Packet3
