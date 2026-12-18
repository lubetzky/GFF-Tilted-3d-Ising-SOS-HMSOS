-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedProjectedOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVZeroImageMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The zero-image UV chart and the actual running planar chart agree after
projection onto the retained modes. Both read the same centered physical
polynomial at the native receiving scale. -/
theorem zeroImage_projectedRead_eq_runningOrigin_of_production
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (M : LastModeMovingCoordinates S G.twist)
    {E : Finset CoefficientRgEdge} {l : ℕ}
    (src : Fin l → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice S)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B : ℝ} (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ R)
    (initial : SourcedJetChart (torusFirstStepModePeriodLattice S)) :
    let O := T.outer
    let A := movingNativeChart O
    let Γ := torusFirstStepModePeriodLattice S
    let P := ExteriorAlgebra.map (G.projection T.native 0)
    let χ := canonicalLegCharacter (G.flavorTwist T.native)
    let read := P.toLinearMap.comp (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes)
      (fun a z => physicalT3SiteGenerator G A (a,z)))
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
    s = O.shell.dStar.val →
    sourcedJetChartDecode Γ src 2 κ ρ (s/2) initial = (fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype)
          (fun n => T.sourceField X (n + 2)) n a z) →
    read seed = read initial := by
  intro O A Γ P χ read J K Q Hist row keep seed bare hBudget hMass hBare hProd hScale hDecode
  have hs₀ : infraredScale T.native.shell 0 = s / 2 := by
    rw [hScale]
    exact uvPlaneExit_infraredScale_zero O
  have hOrigin := T.runningSource_projectedOrigin_eq_twoSlotUVPin_of_gaugedDecode
    G X κ ρ src initial (by simpa only [hs₀] using hDecode)
  have hZero := T.twoSlotUVPin_sub_eq_projected_zeroImageSeed_of_production
    G M src κ ρ s hκ hρ hs X hX hBudget hMass hBare hProd
  let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0
  let pin (Y : CoefficientRgFiniteSource E) := physicalT3HybridPreparedTwoSlot G A 0 V (T.sourceField Y)
  have hZeroRead : read seed = pin X - pin 0 := hZero
  have hInitialRead : read initial = pin X - pin 0 := by
    change P (sourcedJetChartPolynomial Γ src κ ρ (s / 2) (2 * G.modes)
      (fun a z => physicalT3SiteGenerator G A (a,z)) initial) = _
    rw [← hs₀]
    exact hOrigin
  exact hZeroRead.trans hInitialRead.symm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
