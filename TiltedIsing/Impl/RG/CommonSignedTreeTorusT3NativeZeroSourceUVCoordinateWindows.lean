-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVReceiving
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import Mathlib.Tactic

/-! # Exhaustion of signed cutoff-zero receiving coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach Topology

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

/-- Joint finite-subsum bounds on signed coordinate windows pass to
their pointwise limits. The limit at each connected order gives a
balanced chart with the exact cutoff-zero weights. -/
theorem physicalT3_nativeUVReceivingChart_of_coordinateWindows
    {L : Type} (l : Filter L) [l.NeBot]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (κ ρ s B : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (row : ℕ → FiniteVolumeJetIndex Γ → ℂ) (window : L → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hLimit : ∀ k i, Tendsto (fun t => window t k i) l (𝓝 (row k i)))
    (hBal : ∀ k n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
      ∀ x, row k ⟨n, a, x⟩ = 0)
    (hMass : ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in l,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ s p.2 * ‖window t p.1 p.2‖ ≤ B) :
    ∃ diff : ℕ → FiniteVolumeJetChart Γ,
      (∀ k i, diff k i = (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) * row k i) ∧
      (∀ k, WitnessGridChartBalanced (diff k)) ∧
      ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∑ p ∈ I, ‖diff p.1 p.2‖ ≤ B := by
  let w := finiteVolumeJetChartWeight Γ κ ρ s
  let f (k : ℕ) (i : FiniteVolumeJetIndex Γ) := (w i : ℂ) * row k i
  have hNorm (k : ℕ) (i : FiniteVolumeJetIndex Γ) : ‖f k i‖ = w i * ‖row k i‖ := by
    rw [show f k i = (w i : ℂ) * row k i from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i).le]
  have hFinset (I : Finset (ℕ × FiniteVolumeJetIndex Γ)) : ∑ p ∈ I, ‖f p.1 p.2‖ ≤ B := by
    simp_rw [hNorm]
    refine le_of_tendsto (tendsto_finsetSum I fun p _ => ?_) (hMass I)
    exact tendsto_const_nhds.mul (hLimit p.1 p.2).norm
  have hSum := summable_of_sum_le (f := fun p : ℕ × FiniteVolumeJetIndex Γ => ‖f p.1 p.2‖)
    (fun _ => norm_nonneg _) hFinset
  let diff (k : ℕ) : FiniteVolumeJetChart Γ :=
    ⟨f k, memℓp_gen (by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using hSum.prod_factor k)⟩
  refine ⟨diff, fun _ _ => rfl, ?_, hFinset⟩
  intro k n a ha x
  change (w ⟨n, a, x⟩ : ℂ) * row k ⟨n, a, x⟩ = 0
  rw [hBal k n a ha x, mul_zero]

/-- The shifted-grid readout of unweighted cutoff-zero receiving rows.
It uses the original leg characters, mode wedge and exterior factorial. -/
@[expose] noncomputable def physicalT3NativeUVReceivingRowPolynomial
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (row : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T) → ℂ) : Algebra G.modes :=
  let Γ := torusFirstStepModePeriodLattice T
  finiteVolumeJetRowPolynomial Γ D.shell.p (M := Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) Prod.fst
    (fun a => finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) (infraredLabelFlavor a.1, a.2))
    (fun a => finiteVolumeBBFGridField Γ G.grid a.1 a.2)
    (fun k => (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) / ((k + 2).factorial : ℂ))
    (fun n a x => row ⟨n, a, x⟩)

private theorem nativeUVReceivingRowPolynomial_tendsto
    {L : Type} {l : Filter L} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    {row : FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T) → ℂ}
    {window : L → FiniteVolumeJetIndex (torusFirstStepModePeriodLattice T) → ℂ}
    (hLimit : ∀ i, Tendsto (fun t => window t i) l (𝓝 (row i))) :
    Tendsto (fun t => physicalT3NativeUVReceivingRowPolynomial G D (window t)) l
      (𝓝 (physicalT3NativeUVReceivingRowPolynomial G D row)) := by
  simp only [physicalT3NativeUVReceivingRowPolynomial, finiteVolumeJetRowPolynomial]
  refine tendsto_finsetSum _ fun n _ => tendsto_finsetSum _ fun a _ => ?_
  split_ifs
  · refine (tendsto_const_nhds.mul ?_).smul tendsto_const_nhds
    simp only [finiteVolumeJetRowSymbol, tsum_fintype]
    refine tendsto_finsetSum _ fun m _ => (tendsto_finsetSum _ fun x _ => ?_).mul tendsto_const_nhds
    exact (hLimit ⟨n, _, x⟩).mul tendsto_const_nhds
  · exact tendsto_const_nhds

/-- Receive the UV seed directly from exhausted, unweighted signed
coordinates. The finite exterior readout commutes with pointwise
limit on the original projector. The planar orders are independently
identified with the corrected planar endpoint on that projector. -/
theorem physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows
    {Ξ L : Type} [TopologicalSpace Ξ] (l : Filter L) [l.NeBot] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate : ℝ),
    ∀ᶠ β : ℝ in atTop, let slice := F.slice β
    ∀ (hβ : β ∈ slice.betaRange) (δ : ℝ), 0 < δ → ∃ N₀ : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ slice.parameterRange)
      (_Q : RGCoefficientSplitCertificate slice β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let O := P.O i y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let radius := infraredScale D.shell 0
    ∀ {T : RGTorusShape} (hT : T ∈ slice.tori), N₀ ≤ T.scale → rgTorusShapeNorm T ≤ H →
    ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
    hf ▸ frame.member = y → ∀ r : ℝ, r ≠ 0 →
    ∀ (V : JetKernel A.shell.p) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    let input := PhysicalT2BulkHistory.input A V 0
    let cut := P.cut i
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let read := G.read D κ ρ 0
    let Γ := torusFirstStepModePeriodLattice T
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let vac := physicalTorusUVSiteLogOrder slice β ξ hT G frame O cut r G.sites X 0
    let field := physicalTorusUVSiteFieldLogOrder slice β ξ hT G frame O cut r G.sites X 0
    let planeJet := bilinearForm G.modes (Matrix.diagonal
      (physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y)))
    ∀ (h₀ : input.FiniteAt κ ρ radius) (plane : ℕ → Algebra G.modes)
      (row : ℕ → FiniteVolumeJetIndex Γ → ℂ) (window : L → ℕ → FiniteVolumeJetIndex Γ → ℂ),
    HasSum (fun k => proj (plane k)) (proj (read (G.periodize D hκ hρ 0 input h₀) - planeJet)) →
    (∀ k i, Tendsto (fun t => window t k i) l (𝓝 (row k i))) →
    (∀ k n (a : Fin (n + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
      ∀ x, row k ⟨n, a, x⟩ = 0) →
    (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window t k))) l
      (𝓝 (proj (field k - vac k • 1 - plane k)))) →
    (∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ),
      ∀ᶠ t in l, ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ radius p.2 * ‖window t p.1 p.2‖ ≤
        Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * radius))) →
    PhysicalT3NativePreparedUVSeed slice β ξ hT G frame O cut V u hκ hρ Bseed rate δ := by
  obtain ⟨cap, hCap, hReceive⟩ :=
    physicalT3_nativePreparedUVSeed_on_member_of_receivingWindows F hexistence hparity W hSupport hH hlo
  refine ⟨cap, hCap, ?_⟩
  intro s b P hs κ ρ hκ hρ Bseed rate
  filter_upwards [hReceive P hs hκ hρ Bseed rate] with β hReceive
  intro slice hβ δ hδ
  obtain ⟨N₀, hReceive⟩ := hReceive hβ δ hδ
  refine ⟨N₀, ?_⟩
  intro ξ hξ Q i y O A D radius T hT hN hShape G hTwist frame hf hy r hr V u
    input cut proj read Γ X vac field planeJet h₀ plane row window hPlane hLimit hBal hRead hMass
  have hRadius : 0 < radius := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨diff, hCoeff, hBalDiff, hMassDiff⟩ :=
    physicalT3_nativeUVReceivingChart_of_coordinateWindows l Γ κ ρ radius _ hρ hRadius row window
      hLimit hBal hMass
  have hDiff (k : ℕ) : proj (read (diff k)) = proj (field k - vac k • 1 - plane k) := by
    have hDecode : finiteVolumeJetChartDecode Γ κ ρ radius (diff k) =
        (fun n a x => row k ⟨n, a, x⟩) := by
      funext n a x
      rw [finiteVolumeJetChartDecode, hCoeff, mul_div_cancel_left₀]
      exact Complex.ofReal_ne_zero.mpr (finiteVolumeJetChartWeight_pos Γ κ ρ radius hρ hRadius _).ne'
    have hEvaluation : read (diff k) = physicalT3NativeUVReceivingRowPolynomial G D (row k) := by
      change finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid κ ρ radius
        (diff k) = _
      unfold finiteVolumeBBFGridChartPolynomial
      rw [hDecode]
      rfl
    rw [hEvaluation]
    exact tendsto_nhds_unique
      (proj.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp
        (nativeUVReceivingRowPolynomial_tendsto G D (hLimit k))) (hRead k)
  exact hReceive ξ hξ Q i y hT hN hShape G hTwist frame hf hy r hr V u
    h₀ plane diff hPlane hDiff hBalDiff hMassDiff

end TiltedIsing.Impl.RG.Packet3
