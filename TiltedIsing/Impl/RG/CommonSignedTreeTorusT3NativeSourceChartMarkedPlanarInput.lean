-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMarkedPlanarOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMarkedZeroOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTwoSlotParity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Transfer Weak51

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The actual planar input at a marked origin has the gauged sourced chart
as its positive-source part and the periodized matched input as its ordinary
part. The gauged decode also gives the parity needed by the receiving sum. -/
theorem twoSlotPin_eq_projectedCharts_of_gaugedDecode
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (k : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice S)
    (v : SourcedJetChart (torusFirstStepModePeriodLattice S)) :
    let Γ := torusFirstStepModePeriodLattice S
    let D := T.native
    let A := movingNativeChart T.outer
    let s := infraredScale D.shell k
    let τ := G.flavorTwist D
    let χ := canonicalLegCharacter τ
    let P := ExteriorAlgebra.map (G.projection D k)
    let wave a x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated k
    let δ := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k X
    ∀ hV : V.FiniteAt κ ρ s,
    sourcedJetChartDecode Γ e 2 κ ρ s v =
      (fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
        planarSourcedPeriodization Γ (fun _ b j => (χ (b j)).compAddMonoidHom Γ.subtype)
          (fun n => δ (n+2)) n a x) →
    (∀ n (a : Fin (n+2) → JetLeg) x, ¬Even (n+2) →
      sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0) ∧
    physicalT3HybridPreparedTwoSlot G A k V δ =
      P (G.read D κ ρ k (G.periodize D hκ hρ k V hV) +
        sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave v) := by
  intro Γ D A s τ χ P wave V δ hV hDecode
  have hOdd := T.sourceFieldDifference_odd k X
  have hParity n (a : Fin (n+2) → JetLeg) x (hn : ¬Even (n+2)) :
      sourcedJetChartDecode Γ e 2 κ ρ s v n a x = 0 := by
    obtain ⟨l, hl⟩ := Nat.not_even_iff_odd.mp hn
    obtain ⟨q, rfl⟩ : ∃ q, n = 2*q+1 := ⟨l-1, by omega⟩
    rw [hDecode]
    have hZero : δ (2*q+1+2) = 0 := by
      funext a x
      exact hOdd q a x
    simp [planarSourcedPeriodization, finiteVolumeRelativePeriodization, hZero]
  have hDiff := physicalT3_twoSlot_centeredRead_eq_of_gaugedDecode G A k V δ hOdd κ ρ e v hParity hDecode
  have hZero := T.twoSlotPin_zero_eq_projectedOrdinaryChart G E k hκ hρ hV
  have hδ₀ := sourceRGSourceFieldDifference_zero D T.shells T.prescription T.compensated
    T.sourceField (T.sourceField_zero E) k
  rw [hδ₀] at hZero
  change physicalT3HybridPreparedTwoSlot G A k V δ - physicalT3HybridPreparedTwoSlot G A k V 0 =
    P (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave v) at hDiff
  change physicalT3HybridPreparedTwoSlot G A k V 0 =
    P (G.read D κ ρ k (G.periodize D hκ hρ k V hV)) at hZero
  refine ⟨hParity, ?_⟩
  rw [map_add, ← hZero, ← hDiff, add_comm, sub_add_cancel]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
