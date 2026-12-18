-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRestartSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout

/-! # The actual seed at the first native regular scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The alternating smooth seed has the same prepared polynomial and
both scalar guards at the restart scale. Its norm keeps the full
original source-disc bound. -/
theorem physicalT3_uvSmoothAlternatingSeed_regularZero_of_budgets
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {R B Bvac : ℝ} (hR : 0 < R) (hBvac : 0 ≤ Bvac) (hX : ‖X‖ ≤ R)
    (hFactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let s := O.shell.dStar.val
    let row (i : PhysicalT3RootedSourceIndex E (fun _ w => PhysicalT3UVChartFibre T w)) :=
      physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o i.2.1 κ ρ s hρ O.shell.dStar.property i.2.2
    let raw := sourcedJetHalfCarry Γ[T] e 2 κ ρ s hκ hρ O.shell.dStar.property
      (∑' i, physicalT3RootedSourceTerm row X i)
    let seed := sourcedJetChartAlternating Γ[T] e 2 κ ρ (infraredScale D.shell 0) hρ
      (div_pos D.shell.dStar.property (by positivity)) raw
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let vac Y := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let wave (a : JetLeg) (z : (ℤ × ℤ) ⧸ Γ[T]) :=
      finiteVolumeBBFSiteField Γ[T] (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ[T] G.grid) a.1 a.2 z
    PhysicalT3RootedSourceBudget R B row →
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ R →
      Summable (fun k => ‖vac Y k‖) ∧ (∑' k, ‖vac Y k‖) ≤ Bvac) →
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧ ‖seed‖ ≤ 2 * B ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV 0) 0) ≠ 0 ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) 0) ≠ 0 ∧
    (∀ n a x, ¬Even (n+2) → sourcedJetChartDecode Γ[T] e 2 κ ρ (infraredScale D.shell 0) seed n a x = 0) ∧
    proj (physicalT3NativeRegularPrepared G A u (UV X) 0 -
      physicalT3NativeRegularPrepared G A u (UV 0) 0) =
      proj (sourcedJetChartPolynomial Γ[T] e κ ρ (infraredScale D.shell 0) (2 * G.modes) wave seed) := by
  intro A D e s row raw seed UV vac proj wave hBudget hDisc
  obtain ⟨hEven₀, hEven₁, hNorm, hScalar₀, hScalar₁, hOdd, hRead⟩ :=
    physicalT3_uvSmoothChartSeed_regularZero_of_budgets F β ξ hT G S O cut r o ho u X
      κ ρ hκ hρ hR hBvac hX hFactor hBudget hDisc
  let scale := infraredScale D.shell 0
  have hs : 0 < scale := div_pos D.shell.dStar.property (by positivity)
  let L := sourcedJetChartAlternatingCLM Γ[T] e κ ρ scale hρ hs
  have hAlt := sourcedJetChartAlternating_sub_norm_le Γ[T] e 2 κ ρ scale hρ hs raw 0
  change ‖seed - L 0‖ ≤ ‖raw - 0‖ at hAlt
  rw [map_zero, sub_zero, sub_zero] at hAlt
  refine ⟨hEven₀, hEven₁, hAlt.trans hNorm, hScalar₀, hScalar₁, ?_, ?_⟩
  · intro n a x hn
    change sourcedJetChartDecode Γ[T] e 2 κ ρ scale
      (sourcedJetChartAlternating Γ[T] e 2 κ ρ scale hρ hs raw) n a x = 0
    have hZero (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → HexCoord ⧸ Γ[T]) :
        sourcedJetChartDecode Γ[T] e 2 κ ρ scale raw n a x = 0 := hOdd n a x hn
    simp only [sourcedJetChartAlternating_decode, jetKernelOneStepAlternating,
      hZero, mul_zero, Finset.sum_const_zero]
  · rw [show sourcedJetChartPolynomial Γ[T] e κ ρ scale (2*G.modes) wave seed =
        sourcedJetChartPolynomial Γ[T] e κ ρ scale (2*G.modes) wave raw from
      sourcedJetChartPolynomial_alternating Γ[T] e κ ρ scale hρ hs (2*G.modes) wave raw]
    exact hRead

end TiltedIsing.Impl.RG.Packet3
