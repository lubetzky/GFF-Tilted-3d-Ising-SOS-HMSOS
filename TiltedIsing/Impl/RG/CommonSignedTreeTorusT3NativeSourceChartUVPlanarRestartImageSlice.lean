-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRooted
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedCarry

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- A restriction on relative source images is preserved by the signed
projected readout at the receiving scale. Selecting the zero image keeps
each labelled source at its prescribed position relative to the first. -/
theorem physicalFieldBarePlanarSmoothChart_restart_imageSlice_hasSum_projected_of_budget
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {m : ℕ}
    (src : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (active : Finset (Fin G.modes))
    (hSupport : ∀ j ∈ active, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) j) ≠ 0)
    (keep : (m : ℕ) → (Fin m → rgPeriodLattice T.basis) → Prop)
    {R B : ℝ} {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    let Γ := torusFirstStepModePeriodLattice T
    let I (l : ℕ) (e : Fin (l+1) → E) :=
      Σ (k : ℕ) (owner : Fin (l+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let row (i : PhysicalT3RootedSourceIndex E I) :=
      physicalFieldBarePlanarSmoothChart D β ξ w G S O (Subtype.val ∘ i.2.1)
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property) src κ ρ s hρ hs
    let ψ a x := physicalT3SiteGenerator G (movingNativeChart O) (a,x)
    let P := finiteVolumeActiveModeProjection active
    let word (i : PhysicalT3RootedSourceIndex E I) :=
      ExteriorAlgebra.map P (physicalFieldBarePlanarBBFFactor D β ξ w G S O (Subtype.val ∘ i.2.1)
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val •
        ExteriorAlgebra.ιMulti ℂ i.2.2.2.2.2.val.degree
          (fun j => physicalFieldBarePlanarRetainedWave G S O 0 (i.2.2.2.2.2.val.emitter j).2))
    let chosen : Set (PhysicalT3RootedSourceIndex E I) :=
      {i | keep i.1 i.2.2.2.2.1.val.2}
    let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
    let seed := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
      (carry (∑' i : chosen, physicalT3RootedSourceTerm row X i.val))
    PhysicalT3RootedSourceBudget R B row →
    HasSum (fun i : chosen => physicalT3RootedSourceTerm word X i.val) (ExteriorAlgebra.map P
      (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes) ψ seed)) := by
  intro Γ I row ψ P word chosen carry seed hBudget
  let read := sourcedJetChartPolynomial Γ src κ ρ s (2 * G.modes) (fun a x => P (ψ a x))
  let L : SourcedJetChart Γ →L[ℂ] Algebra G.modes :=
    ⟨read, sourcedJetChartPolynomial_continuous Γ src κ ρ s (2 * G.modes) (fun a x => P (ψ a x))⟩
  have hSum := ((physicalT3_rootedSourceTerm_summable_norm_of_budget row hBudget hX).of_norm.subtype chosen).hasSum
  have hRead : ExteriorAlgebra.map P (sourcedJetChartPolynomial Γ src κ ρ (s/2) (2 * G.modes) ψ seed) =
      L (∑' i : chosen, physicalT3RootedSourceTerm row X i.val) := by
    dsimp only [seed, carry]
    rw [sourcedJetChartPolynomial_alternating, sourcedJetChartPolynomial_halfCarry,
      sourcedJetChartPolynomial_map]
    rfl
  rw [hRead]
  refine (L.hasSum hSum).congr_fun ?_
  intro i
  let j := i.val
  have hWord : L (row j) = word j :=
    physicalFieldBarePlanarSmoothChart_projected D β ξ w G S O (Subtype.val ∘ j.2.1)
      j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2.val (Nat.sub_add_cancel j.2.2.2.2.2.property)
      src κ ρ s hρ hs active hSupport
  change physicalT3RootedSourceTerm word X j = L (physicalT3RootedSourceTerm row X j)
  simp only [physicalT3RootedSourceTerm, map_smul, hWord]

end TiltedIsing.Impl.RG.Packet3
