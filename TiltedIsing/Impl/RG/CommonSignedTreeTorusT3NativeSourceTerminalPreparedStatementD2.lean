-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalPreparedRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
import Mathlib.Tactic

/-! # The prepared terminal mixed-row estimate on the D2 trajectory -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The balanced site rows of the actual incoming difference in prepared
field units. The projection, degree cap, and derivative weights agree with
the D2 terminal test ( and Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def PhysicalT3NativeTerminalPreparedRows
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (J b' : ℕ) (r C : ℝ) : Prop :=
  ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
  ∀ {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes), m ≤ b' →
  (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (I i)) ≠ 0) →
  ∃ (R : Fin (m + 2) → Type) (_ : ∀ k, Fintype (R k)) (K : ∀ k, R k → ℂ)
    (w : ∀ k, R k → Fin (2 * (k.val + 1)) → JetLeg ×
      (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell J
    let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) ∧
    project (physicalT3NativeRegularPrepared G A u (UV X) J -
      physicalT3NativeRegularPrepared G A u (UV 0) J) =
      project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) ∧
    ∀ k, (∑ i, s ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
      C * s ^ (1 / 2 - (k.val + 1 : ℝ))

/-- The prepared-row estimate gives the D2 terminal clause at the same
cutoff and source disc. The matched trajectory supplies the field-ratio bound. -/
theorem physicalT3_nativeTerminalMixedRowsD2_of_matchedPreparedRows
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    {torus : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid torus)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (J b' : ℕ) (r C : ℝ) (hC : 0 ≤ C) :
    let A := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state A T.compensated
    PhysicalT3NativeTerminalPreparedRows G A u UV J b' r C →
      PhysicalT3NativeTerminalMixedRowsD2 G A u UV J b' r ((5 / 4 : ℝ) ^ (b' + 2) * C) := by
  intro A u hRows
  have hz : ‖KernelChart.z (u J).1‖ ≤ 1 / 4 := by
    obtain ⟨_, _, hratio⟩ := hM.ratios
    obtain ⟨heq, _, hsmall, _⟩ := hratio J
    rw [T.nativeState_ratio_eq hM J, ← heq]
    exact hsmall.le.trans (by norm_num)
  exact physicalT3_nativeTerminalMixedRowsD2_of_preparedRows G A u UV J b' r C hC hz hRows

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach NNReal
open scoped Classical

local instance terminalPreparedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The prepared terminal mixed-row bound on the matched member of the
estimate. The constants, source disc, and torus threshold retain
D2's order. The grid, UV polynomial, and incoming state are those of the
same matched trajectory. -/
@[expose] def PhysicalT3NativeTerminalPreparedStatementD2
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (support lo p : ℝ) (b' : ℕ) : Prop :=
  0 < lo →
  ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
    s.val ≤ cap → b ≤ 1 →
    let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
    VacuumPlanarMemberOuterCap P.C field.val p →
    ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
    ∀ (rsel : ℝ≥0) (Bsel qsel : ℝ), 0 < rsel → rsel ≤ 1 → 0 < Bsel → 0 < qsel →
    (∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∃ hβ : β ∈ D.betaRange, ∀ θ : F.K,
        let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ θ.val
          (coefficientRgSlopeMemSlice F.range θ.property β))
        ∀ (i : W.weights) (z : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
          ∀ (σ : ℝ≥0), σ ≤ rsel →
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
              (P.packing i) sites z) a field σ ≤
              ENNReal.ofReal (Bsel * (Real.exp (-qsel * Real.rpow β (2 / 5)) + (σ : ℝ)))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ,
    ∀ E : Finset CoefficientRgEdge,
    ∃ r : ℝ, 0 < r ∧
    ∀ β : ℝ, β₀ ≤ β → let D := F.D.slice β
    ∀ (hb : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ {x y : ℝ} (hx : (x,y) ∈ F.K) (i : W.weights) (d : ℝ) (sites : ℕ ≃ HexCoord)
      (z : DressedSourceParameter s.val b)
      (hm : firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel
          (Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y)
            (coefficientRgSlopeMemSlice F.range hx β)))
          (P.K i) P.packingSize (P.packing i) sites z) a
          ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩ 0 ≤ ENNReal.ofReal d)
      (coordinates : SourceCriticalCoordinates),
    let T : Packet8NativeTrajectoryAt hb hx i.val d :=
      ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
    T.IsMatched →
    ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
      N₀ ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
    ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
    ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
      (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
    ∀ (r' : ℝ), r' ≠ 0 →
    let Ach := movingNativeChart T.outer
    let UV X := physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer (P.cut i) r'
      G.sites E X
    ∀ J : ℕ, lo ≤ (torus.scale : ℝ) * infraredScale (physicalNativeShellChart Ach).shell J →
      PhysicalT3NativeTerminalPreparedRows G Ach
        (PhysicalT2BulkHistory.state Ach T.compensated) UV J b' r C

end TiltedIsing.Impl.RG.Weak51

