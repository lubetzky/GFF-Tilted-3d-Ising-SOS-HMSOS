-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlanarRestartImageSlice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlanePinReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneImageWordSum
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceActiveSymbolTest
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable local instance zeroImageReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance zeroImageReadoutSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem weightedActiveCoord {n : ℕ} (active : Finset (Fin n))
    (I : Finset (Fin (2*n))) (hI : ∀ v ∈ I, finiteVolumeActiveModeProjection active
      (Pi.basisFun ℂ (Fin (2*n)) v) = Pi.basisFun ℂ (Fin (2*n)) v)
    (a : ℂ) (z : Algebra n) :
    a * (monomialBasis n).coord I z =
      (monomialBasis n).coord I (a • ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) z) := by
  rw [map_smul, smul_eq_mul, finiteVolumeActiveModeProjection_preserves_coord active I hI]

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The zero relative source image reads the actual centered two-slot input
on retained positive exterior coordinates. The production and chart series
use the same ordered labels, including repeated occurrences. -/
theorem twoSlotUVPin_coord_eq_zeroImageSeed_of_production
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (M : LastModeMovingCoordinates S G.twist)
    {E : Finset CoefficientRgEdge} {l : ℕ}
    (src : Fin l → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice S)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B : ℝ} (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ R)
    (I : Finset (Fin (2 * G.modes))) (hI : 2 ≤ I.card) :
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
    let bare (j : J) (k : ℕ) (p : Q j.1 j.2 k)
        (a : PhysicalFieldBarePlanarHistory p.2.val.1 G.modes) :=
      physicalFieldBarePlanarCutoffRow (F.D.slice β) β (x,y) (T.packetOne.K T.weight).weights
        G M O (Subtype.val ∘ j.2) p.1 p.2 a 0 I
    (∀ v ∈ active, nativeAdaptedInfraredCutoff A 0 (physicalT3NativeMomentum G A v) ≠ 0) →
    (∀ v ∈ I, G.projection T.native 0 (Pi.basisFun ℂ (Fin (2 * G.modes)) v) =
      Pi.basisFun ℂ (Fin (2 * G.modes)) v) →
    PhysicalT3RootedSourceBudget R B row →
    (∀ n a, 2 ≤ n → Summable (fun z : J × (Fin n → Pt) => ‖K z.1 n a z.2‖)) →
    (∀ j : J, Summable (fun i : Σ p : (Σ k, Q j.1 j.2 k),
      PhysicalFieldBarePlanarHistory p.2.2.val.1 G.modes => ‖bare j i.1.1 i.1.2 i.2‖)) →
    (∀ j : J, (monomialBasis G.modes).coord I
      (P ((physicalKernelGrid G A).source 0 (T.correctedSource (List.ofFn (Subtype.val ∘ j.2))))) =
        ∑' k, ∑' i : {i : Σ p : Q j.1 j.2 k, PhysicalFieldBarePlanarHistory p.2.val.1 G.modes //
          i.1.2.val.2 = 0}, bare j k i.val.1 i.val.2) →
    (monomialBasis G.modes).coord I
      (P (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes)
        (fun a z => physicalT3SiteGenerator G A (a,z)) seed)) =
      (monomialBasis G.modes).coord I (pin X - pin 0) := by
  classical
  intro O A Γ active P pin J K Q Hist row keep seed bare hSupport hActive hBudget hMass hBare hProduction
  let c := ((monomialBasis G.modes).coord I).toContinuousLinearMap
  let emit (i : PhysicalT3RootedSourceIndex E Hist) :=
    physicalFieldBarePlanarBBFFactor (F.D.slice β) β (x,y) (T.packetOne.K T.weight).weights
      G M O (Subtype.val ∘ i.2.1) i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val •
      ExteriorAlgebra.ιMulti ℂ i.2.2.2.2.2.val.degree
        (fun v => physicalFieldBarePlanarRetainedWave G M O 0 (i.2.2.2.2.2.val.emitter v).2)
  have hChart := physicalFieldBarePlanarSmoothChart_restart_imageSlice_hasSum_projected_of_budget
    (F.D.slice β) β (x,y) (T.packetOne.K T.weight).weights G M O src κ ρ s hκ hρ hs
    active hSupport (fun _ γ => γ = 0) hX hBudget
  have hCoord : HasSum (fun i : keep => (∏ v, X (i.val.2.1 v)) * c (emit i.val))
      (c (P (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes)
        (fun a z => physicalT3SiteGenerator G A (a,z)) seed))) := by
    refine (c.hasSum hChart).congr_fun ?_
    intro i
    let a := ∏ v, X (i.val.2.1 v)
    change a * (monomialBasis G.modes).coord I (emit i.val) =
      (monomialBasis G.modes).coord I (a • ExteriorAlgebra.map
        (finiteVolumeActiveModeProjection active) (emit i.val))
    exact weightedActiveCoord active I hActive a (emit i.val)
  let fibre (j : J) :=
    Σ p : {p : Σ k, Q j.1 j.2 k // p.2.2.val.2 = 0},
      {h : UVPlaneFastTupleHistory p.val.2.2.val.1 // 2 ≤ h.degree}
  let reindex : (Σ j : J, fibre j) ≃ keep :=
    { toFun := fun ⟨⟨m,e⟩,⟨⟨⟨k,owner,p⟩,hp⟩,h⟩⟩ => ⟨⟨m,e,k,owner,p,h⟩,hp⟩
      invFun := fun ⟨⟨m,e,k,owner,p,h⟩,hp⟩ => ⟨⟨m,e⟩,⟨⟨⟨k,owner,p⟩,hp⟩,h⟩⟩
      left_inv := by rintro ⟨⟨m,e⟩,⟨⟨⟨k,owner,p⟩,hp⟩,h⟩⟩; rfl
      right_inv := by rintro ⟨⟨m,e,k,owner,p,h⟩,hp⟩; rfl }
  have hRe := reindex.hasSum_iff.mpr hCoord
  have hGroup := hRe.sigma (fun j => (hRe.summable.sigma_factor j).hasSum)
  have hPin := T.twoSlotUVPin_coord_hasSum_originalSourceWords_of_jointMass G X I hMass
  change c (P (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes)
    (fun a z => physicalT3SiteGenerator G A (a,z)) seed)) =
    (monomialBasis G.modes).coord I (pin X - pin 0)
  refine (hGroup.congr_fun ?_).unique hPin
  intro j
  rw [hProduction j, physicalFieldBarePlanar_cutoffZero_bareImage_eq_wordCoordinates_of_summable
    (F.D.slice β) β (x,y) (T.packetOne.K T.weight).weights G M O (Subtype.val ∘ j.2) I hI 0 (hBare j)]
  let a := ∏ v, X (j.2 v)
  let f (i : fibre j) := c (emit (reindex ⟨j,i⟩).val)
  have hp : Summable (fun i : fibre j => a * f i) := hRe.summable.sigma_factor j
  change _ = ∑' i : fibre j, a * f i
  rw [hp.tsum_sigma]
  simp only [tsum_mul_left]
  congr 1
  apply tsum_congr
  intro p
  apply tsum_congr
  intro h
  change _ = c (_ • _)
  rw [c.map_smul, smul_eq_mul]
  rfl

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
