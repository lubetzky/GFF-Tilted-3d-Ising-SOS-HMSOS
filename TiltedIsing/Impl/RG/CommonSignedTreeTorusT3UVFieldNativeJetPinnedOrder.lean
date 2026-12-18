-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetFibreTranslation

/-! # The pinned native field polynomial at each positive connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Sum the signed derivative-labelled histories at each first-leg-pinned
coordinate on the supplied native grid. The projected readout is the
native order with the scalar removed. The chart and the jet divisor
belong to this same frame, including at singular twists. -/
theorem physicalT3_uvNativeFieldOrder_eq_pinnedDerivativeHistoryFibres_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ j, physicalTorusUVJetFactor G frame (P.O i y) 0 j ≠ 0)
    (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    let O := P.O i y
    let cut := P.cut i
    let D := physicalNativeShellChart (movingNativeChart O)
    let c (n : ℕ) (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[T]) :=
      physicalT3UVFieldAlternatingImageFibre
        (fun v => physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix cut r k (n+2)
          (fun i => (v i).1) (fun i => (v i).2)) (fun i => (α i, x i))
    let pin (j : FiniteVolumeJetIndex Γ[T]) := c j.1 j.2.1 (Fin.cons 0 j.2.2)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    proj (physicalT3NativeUVReceivingRowPolynomial G D (physicalT3UVPinSiteCoefficient G D pin)) =
      physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) • 1 := by
  intro O cut D c pin proj X
  have hSetup : sourceFastSetup frame.family frame.member = sourceFastSetup (P.fast i) y := by
    cases frame with
    | mk family member n order J q scale hScale =>
      change family = P.fast i at hf
      subst family
      change member = y at hy
      subst member
      rfl
  have hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact (P.chart i y).2.1
  have hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact physicalTorusUVOuterCutoff_eq_of_physicalChart (P.fast i) y O (P.chart i y)
  exact physicalT3_uvNativeFieldOrder_eq_pinnedDerivativeHistoryFibres_of_translation
    F β ξ hT G frame O hp hχ ix hden cut r k
    (fun n α x t => physicalT3_uvNativeJetHistoryFibre_alternating_translate
      P i y F β hβ ξ hξ hT G frame hf hy ix r hr k (n+2) (by omega) (fun j => (α j,x j)) t)

end TiltedIsing.Impl.RG.Packet3
