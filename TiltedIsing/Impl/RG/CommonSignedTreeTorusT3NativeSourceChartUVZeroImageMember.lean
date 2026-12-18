-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVZeroImageProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPositiveExterior
import TiltedIsing.Impl.RG.GaussianPartialProjection
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

local instance uvZeroImageFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Identify the endpoint in the image-by-image production theorem with
the supplied trajectory's correction, including every empty child
subword used by source allocation. -/
theorem correctedSource_eq_imageProductionEndpoint (T : Packet8NativeTrajectoryAt hb hx w d)
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) 1 T.sites T.parameter)
        T.spatialWeight T.fieldWeight ≠ ⊤) :
    let O := T.outer
    let V := (movingFirstStepPhysicalInteraction T.split T.packetOne.packingSize
      (T.packetOne.packing T.weight) (T.packetOne.K T.weight) T.parameter T.sites
      T.spatialWeight T.fieldWeight (movingNativeScale O.shell.dStar) O.shell.p
      (physicalT2_nativeSeparated O) hK).toJetKernel
    let U : SourceWord → Raw := fun
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val T.parameter.val).value
      | f :: fs => firstStepOrderedSourceEndpoint T.bulk O.shell.p (f,fs)
    T.correctedSource = physicalNativeUVBulkSource O U := by
  intro O V U
  unfold correctedSource physicalT2CorrectedSource
  dsimp only
  congr 1

/-- On the actual two-slot input, the retained positive even coordinate
identity determines the complete centered projected polynomial. -/
theorem twoSlotUVPin_sub_eq_projected_zeroImageSeed_of_production
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (M : LastModeMovingCoordinates S G.twist)
    {E : Finset CoefficientRgEdge} {l : ℕ}
    (src : Fin l → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice S)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B : ℝ} (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ R)
    :
    let O := T.outer
    let A := movingNativeChart O
    let Γ := torusFirstStepModePeriodLattice S
    let active := physicalT3RetainedModes G A 0
    let P := ExteriorAlgebra.map (G.projection T.native 0)
    let pin (Y : CoefficientRgFiniteSource E) := physicalT3HybridPreparedTwoSlot G A 0
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0) (T.sourceField Y)
    let J := Σ m : ℕ, Fin (m+1) → E
    let K (j : J) : Raw := fun n a p =>
      T.correctedSource (List.ofFn (Subtype.val ∘ j.2)) n a p * ∏ v, X (j.2 v)
    let Q (m : ℕ) (e : Fin (m+1) → E) (k : ℕ) :=
      Σ owner : Fin (m+1) → Fin (k+1), VacuumPlanarTuple S (Subtype.val ∘ e) owner
    let Hist (m : ℕ) (e : Fin (m+1) → E) :=
      Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (p : VacuumPlanarTuple S (Subtype.val ∘ e) owner),
        {h : UVPlaneFastTupleHistory p.val.1 // 2 ≤ h.degree}
    let row (i : PhysicalT3RootedSourceIndex E Hist) :=
      physicalFieldBarePlanarSmoothChart (F.D.slice β) β (x,y) (T.packetOne.K T.weight).weights
        G M O (Subtype.val ∘ i.2.1) i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val
        (Nat.sub_add_cancel i.2.2.2.2.2.property) src κ ρ s hρ hs
    let keep : Set (PhysicalT3RootedSourceIndex E Hist) := {i | i.2.2.2.2.1.val.2 = 0}
    let seed := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
      (sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
        (∑' i : keep, physicalT3RootedSourceTerm row X i.val))
    let bare (I : Finset (Fin (2 * G.modes))) (j : J) (k : ℕ) (p : Q j.1 j.2 k)
        (a : PhysicalFieldBarePlanarHistory p.2.val.1 G.modes) :=
      physicalFieldBarePlanarCutoffRow (F.D.slice β) β (x,y) (T.packetOne.K T.weight).weights
        G M O (Subtype.val ∘ j.2) p.1 p.2 a 0 I
    PhysicalT3RootedSourceBudget R B row →
    (∀ n a, 2 ≤ n → Summable (fun z : J × (Fin n → Pt) => ‖K z.1 n a z.2‖)) →
    (∀ I : Finset (Fin (2 * G.modes)), 2 ≤ I.card → Even I.card →
      ∀ j : J, Summable (fun i : Σ p : (Σ k, Q j.1 j.2 k),
      PhysicalFieldBarePlanarHistory p.2.2.val.1 G.modes => ‖bare I j i.1.1 i.1.2 i.2‖)) →
    (∀ I : Finset (Fin (2 * G.modes)), 2 ≤ I.card → Even I.card →
      ∀ j : J, (monomialBasis G.modes).coord I
      (P ((physicalKernelGrid G A).source 0 (T.correctedSource (List.ofFn (Subtype.val ∘ j.2))))) =
        ∑' k, ∑' i : {i : Σ p : Q j.1 j.2 k, PhysicalFieldBarePlanarHistory p.2.val.1 G.modes //
          i.1.2.val.2 = 0}, bare I j k i.val.1 i.val.2) →
    P (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes)
      (fun a z => physicalT3SiteGenerator G A (a,z)) seed) = pin X - pin 0 := by
  classical
  intro O A Γ active P pin J K Q Hist row keep seed bare hBudget hMass hBare hProd
  have hSupport (v : Fin G.modes) (hv : v ∈ active) :
      nativeAdaptedInfraredCutoff A 0 (physicalT3NativeMomentum G A v) ≠ 0 := by
    change v ∈ Finset.univ.filter (fun j =>
      nativeAdaptedInfraredCutoff A 0 (physicalT3NativeMomentum G A j) ≠ 0) at hv
    exact (Finset.mem_filter.mp hv).2
  have hOdd := physicalFieldBarePlanarSmoothChart_zeroImageSeed_decode_odd (F.D.slice β) β (x,y)
    (T.packetOne.K T.weight).weights G M O src κ ρ s hκ hρ hs X hX hBudget
  let ψ a z := physicalT3SiteGenerator G A (a,z)
  let read := sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes) ψ seed
  let grid := physicalKernelGrid G A
  let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0
  let W (Y : CoefficientRgFiniteSource E) := grid.bulk 0 V + grid.periodizedSource 0 (T.sourceField Y)
  have hPin (Y : CoefficientRgFiniteSource E) : pin Y = P (W Y) := rfl
  have hDiff : pin X - pin 0 = P (W X - W 0) := by rw [hPin, hPin, map_sub]
  have hGuard (Y : CoefficientRgFiniteSource E) :
      GrassmannEven (pin Y) ∧ grassmannScalarPart G.modes (pin Y) = 0 :=
    T.twoSlotPin_even_scalar G 0 Y
  have hEven : GrassmannEven (pin X - pin 0) := by
    intro I hI
    change (monomialBasis G.modes).coord I (pin X - pin 0) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (((hGuard X).1 I hI).trans ((hGuard 0).1 I hI).symm)
  have hScalar : grassmannScalarPart G.modes (pin X - pin 0) = 0 := by
    rw [map_sub, (hGuard X).2, (hGuard 0).2, sub_zero]
  rw [hDiff] at hEven hScalar ⊢
  refine activeExteriorMap_eq_of_positiveEven_coords active read (W X - W 0)
    (grassmannEven_exteriorMap _ (sourcedJetChartPolynomial_even_of_decodeOdd
      Γ src κ ρ (s/2) (2 * G.modes) ψ seed hOdd)) hEven ?_ hScalar ?_
  · rw [grassmannScalarPart_exteriorMap, sourcedJetChartPolynomial_scalarPart_eq_zero]
  · intro I hI he hActive
    change (monomialBasis G.modes).coord I (P read) =
      (monomialBasis G.modes).coord I (P (W X - W 0))
    rw [← hDiff]
    exact T.twoSlotUVPin_coord_eq_zeroImageSeed_of_production G M src κ ρ s hκ hρ hs X hX I hI
      hSupport hActive hBudget hMass (hBare I hI he) (hProd I hI he)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
