-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum

/-! # Signed UV receiving windows on the selected zero-source member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

local instance selectedWindowsOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The pre-projection specialization of S-8 at cutoff zero, with empty
source set, zero source and the first exterior leg pinned. The windows are
the signed torus-minus-plane differences after summing each receiving fibre.
The S-8 bound is joint in connected order and retained exterior coordinates
of degree `n + 2`, at the working chart weights. The signed projected limits
use the independent planar orders with the deterministic residual subtracted. -/
@[expose] def PhysicalT3NativeUVReceivingWindows
    {Ξ L : Type} [TopologicalSpace Ξ] (l : Filter L) (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (V : JetKernel (movingNativeChart O).shell.p)
    (setup : PhysicalDispersionSetup) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (Buv rate δ : ℝ) : Prop :=
  let A := movingNativeChart O
  let D := physicalNativeShellChart A
  let radius := infraredScale D.shell 0
  let input := PhysicalT2BulkHistory.input A V 0
  let Γ := torusFirstStepModePeriodLattice T
  let proj := ExteriorAlgebra.map (G.projection D 0)
  let read := G.read D κ ρ 0
  let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
  let planeJet := bilinearForm G.modes (Matrix.diagonal
    (physicalT3NativePlanarUVResidualDiagonal G O setup))
  ∀ h₀ : input.FiniteAt κ ρ radius,
  ∃ (r : ℝ) (plane : ℕ → Algebra G.modes)
    (row : ℕ → FiniteVolumeJetIndex Γ → ℂ) (window : L → ℕ → FiniteVolumeJetIndex Γ → ℂ),
    r ≠ 0 ∧
    HasSum (fun k => proj (plane k)) (proj (read (G.periodize D hκ hρ 0 input h₀) - planeJet)) ∧
    (∀ k i, Tendsto (fun t => window t k i) l (𝓝 (row k i))) ∧
    (∀ k n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
      ∀ x, row k ⟨n, a, x⟩ = 0) ∧
    (let vac := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0
     let field := physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0
     ∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window t k))) l
       (𝓝 (proj (field k - vac k • 1 - plane k)))) ∧
    ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in l,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ radius p.2 * ‖window t p.1 p.2‖ ≤
        Buv * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * radius))

/-- Conditional native zero-source comparison on a single packet member
selected with pressure and exact-zero guards. The matched corrected endpoint
supplies the initial norm and regular history. The pre-projection S-8
input supplies the quantitative UV seed at the same weights. The proof
combines the size thresholds before choosing the slope, grid and twist
and retains the complex Fourier Jacobian phase in the boundary product. -/
theorem physicalT3_nativeZeroSource_on_selectedMember_of_uvWindows_and_matchedEndpoint
    {L : Type} (l : Filter L) [l.NeBot]
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (H : ℝ) (hH : 0 < H) (hShape : F.D.shapeConstant ≤ H) :
    ∃ support > 0, ∃ lo > 0, ∃ I c₁ cΓ : ℝ, 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ (κ ρ space : ℝ) (hκ : 0 < κ) (hρ : 2 ≤ ρ) (ε : ConditionalRGDegreeParameter),
      0 < space ∧
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    ∃ (_pressure : VacuumPacketOneOuterPressure P ε) (a : {x : ℝ // 0 < x})
      (Bmark qmark : ℝ), 0 < Bmark ∧ 0 < qmark ∧
    ∀ (Cd cd : ℝ), Bmark ≤ Cd → 0 < cd → cd ≤ qmark →
    ∀ (Buv rate C r Y : ℝ), 0 ≤ Buv → 0 < rate → 0 ≤ C → 0 < r → 0 ≤ Y →
    ∃ Cdet A S g Cr Cu Cq K L : ℝ, 0 < Cdet ∧ 0 ≤ A ∧ 0 < S ∧ 0 < g ∧
      S ≤ min (g/2) (g^2/8) ∧ 0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop, let Fβ := F.D.slice β
    ∀ (hβ : β ∈ Fβ.betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (sites : ℕ ≃ HexCoord),
    let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
    let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ.val hξ)
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
    let A₀ := movingNativeChart (P.O i y)
    let D := physicalNativeShellChart A₀
    let δ := coefficientRgMovingScale Cd cd β
    ‖y.val‖ ≤ Y * δ →
    ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
    let V := physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hw)
    let u := PhysicalT2BulkHistory.state A₀ V
    ∀ (hMatchedEndpoint :
      ∃ (κFlow ρFlow : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
      M.FlowIsCausal ∧ V.PhysicalReal ∧ M.initialInteraction = V ∧ M.UniformBounds C r ∧
      M.dBeta ≤ δ)
    (hS8Preprojection :
      ∀ {T : RGTorusShape} (hT : T ∈ Fβ.tori), Nseed ≤ T.scale → rgTorusShapeNorm T ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
      ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
        hf ▸ frame.member = y ∧
        PhysicalT3NativeUVReceivingWindows l Fβ β ξ.val hT G frame (P.O i y) (P.cut i) V
          (sourceFastSetup (P.fast i) y)
          (ρ := ρ) hκ.le (by linarith) Buv rate δ),
    let Δ := physicalT3NativeVacuumDensity Fβ β ξ.val P i y V u ρ cGram
    let setup := sourceFastSetup (P.fast i) y
    let p := hmsosTunedDressedPressure setup + Δ.re
    let B := Cdet * Real.exp 1
    let cLower := B⁻¹ * (g^2/8)
    let CUpper := 4 * (B * ((A + S)^2 + S) + 1)
    PhysicalT3NativeZeroSourceAt hβ hξ P i y Δ u H lo (2*lo) 1 Cdet A S g Cd cd Cr Cu Cq K L N₀ ∧
      0 < cLower ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ cLower CUpper p ∧
      HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L Cd cd Δ p := by
  let capSpec (s lo : {x : ℝ // 0 < x}) :=
    physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows l F.D hexistence hparity W
      s.property hH lo.property
  let capFor (s lo : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} :=
    ⟨Classical.choose (capSpec s lo), (Classical.choose_spec (capSpec s lo)).1⟩
  obtain ⟨support, hSupport, lo, hlo, I, c₁, cΓ, hI, hc₁, hcΓ, κ, ρ, space, hκ, hρ, ε, hSpace,
    s, b, P, hsCap, pressure, a, Bmark, qmark, hBmark, hqmark, hProvider⟩ :=
      physicalT3_nativeZeroSource_on_selectedMember_below_cap_of_uvSeed_and_matchedEndpoint
        F hF W hexistence hparity hbulk H hH hShape capFor
  refine ⟨support, hSupport, lo, hlo, I, c₁, cΓ, hI, hc₁, hcΓ, κ, ρ, space, hκ, hρ, ε, hSpace,
    s, b, P, pressure, a, Bmark, qmark, hBmark, hqmark, ?_⟩
  intro Cd cd hCd hcd hcdLe Buv rate C r Y hBuv hRate hC hr hY
  have hρpos : 0 < ρ := by linarith
  have hReceive := (Classical.choose_spec (capSpec ⟨support, hSupport⟩ ⟨lo, hlo⟩)).2
    P hsCap hκ.le hρpos Buv rate
  obtain ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, hβ⟩ :=
    hProvider Cd cd hCd hcd hcdLe Buv rate C r Y hBuv hRate hC hr hY
  refine ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, ?_⟩
  filter_upwards [hβ, hReceive] with β hβ hReceive
  intro Fβ hβN Nseed
  have hδ : 0 < coefficientRgMovingScale Cd cd β := mul_pos (hBmark.trans_le hCd) (Real.exp_pos _)
  obtain ⟨Nuv, hReceive⟩ := hReceive hβN _ hδ
  obtain ⟨N₀, hN₀, hPoint⟩ := hβ hβN (max Nseed Nuv)
  refine ⟨N₀, (le_max_left ..).trans hN₀, ?_⟩
  intro ξ i y sites hξ Q c w A₀ D δ hy
  obtain ⟨hw, hPoint⟩ := hPoint ξ i y sites hy
  refine ⟨hw, ?_⟩
  intro V u hMatchedEndpoint hS8Preprojection
  apply hPoint hMatchedEndpoint
  intro h₀ T hT hN hShapeT G hTwist
  obtain ⟨frame, hf, hyf, hWindows⟩ :=
    hS8Preprojection hT ((le_max_left ..).trans hN) hShapeT G hTwist
  obtain ⟨rUV, plane, row, window, hrUV, hPlane, hLimit, hBal, hRead, hMass⟩ := hWindows h₀
  exact ⟨frame, hf, hyf, hReceive ξ.val hξ Q i y hT ((le_max_right ..).trans hN) hShapeT
    G hTwist frame hf hyf rUV hrUV V u h₀ plane row window hPlane hLimit hBal hRead hMass⟩

end TiltedIsing.Impl.RG.Packet3
