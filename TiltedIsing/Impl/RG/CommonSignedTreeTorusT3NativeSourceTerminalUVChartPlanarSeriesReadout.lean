-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesCutoff
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartSeriesReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedCarry
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Projected readout on the complete shell-zero planar field carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

local instance planarSeriesReadoutSMul (j : ℕ) : ContinuousSMul ℂ (Algebra j) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra j).norm_smul_le).continuousSMul

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The lift changes the Fourier phase before projection, but the ordered
source anchors used by every chart row agree in the quotient. -/
theorem vacuumLiftedSourceEdge_modeAnchor_eq
    (T : RGTorusShape) {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (γ : Fin m → rgPeriodLattice T.basis) (j : Fin (m+1)) :
    (torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T e γ j).1 : Q[T]) =
      (torusFirstStepModeCoordinates (e j).1 : Q[T]) := by
  let l := Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 γ j
  let p := torusFirstStep_periodModeEquiv T l
  change (torusFirstStepModeCoordinates ((e j).1 + l.val) : Q[T]) = _
  rw [map_add, QuotientAddGroup.mk_add]
  change (torusFirstStepModeCoordinates (e j).1 : Q[T]) + (p.val : Q[T]) = _
  rw [(QuotientAddGroup.eq_zero_iff p.val).mpr p.property, add_zero]

private theorem planarChartOfDegree_readout_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d n cap : ℕ}
    (src : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hn : cap ≤ n) (ψ : JetLeg → ((ℤ × ℤ) ⧸ Γ) → GeneratorSpace d)
    (R : (Fin (n+2) → JetLeg) → (Fin (n+2) → ((ℤ × ℤ) ⧸ Γ)) → ℂ) :
    sourcedJetChartPolynomial Γ src κ ρ s cap ψ (sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n R) = 0 := by
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  have hi : n ≠ i.val := by omega
  simp [sourcedJetChartOfDegree_decode, sourcedJetRowsOfDegree, hi]

/-- Read one smooth bare history on the native active modes. Degrees beyond
the finite exterior dimension vanish on both sides. -/
theorem physicalFieldBarePlanarSmoothChart_projected
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → Q[T])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (active : Finset (Fin G.modes))
    (hSupport : ∀ j ∈ active, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) j) ≠ 0) :
    let ψ a x := physicalT3SiteGenerator G (movingNativeChart O) (a,x)
    let A := finiteVolumeActiveModeProjection active
    let read := sourcedJetChartPolynomial Γ[T] src κ ρ s (2 * G.modes) (fun a x => A (ψ a x))
    read (physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs) =
      ExteriorAlgebra.map A
        (physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h •
          ExteriorAlgebra.ιMulti ℂ h.degree (fun j =>
            physicalFieldBarePlanarRetainedWave G S O 0 (h.emitter j).2)) := by
  intro ψ A read
  let v (j : Fin h.degree) := physicalFieldBarePlanarRetainedWave G S O 0 (h.emitter j).2
  by_cases hc : n < 2 * G.modes
  · have hw := (physicalFieldBarePlanarSmoothChart_projected_word D β ξ w G S O e
      owner u h hn hc src κ ρ s hρ hs active hSupport).1
    rw [sourcedJetChartPolynomial_map] at hw
    have hcast {d : ℕ} (hd : n+2 = d) (V : Fin d → GeneratorSpace G.modes) :
        ExteriorAlgebra.ιMulti ℂ (n+2) (fun j => V (Fin.cast hd j)) =
          ExteriorAlgebra.ιMulti ℂ d V := by
      subst d
      rfl
    change read _ = ExteriorAlgebra.map A (_ • ExteriorAlgebra.ιMulti ℂ h.degree v)
    rw [← hcast hn v]
    exact hw
  · have hz : ExteriorAlgebra.ιMulti ℂ h.degree v = 0 := by
      apply (monomialBasis G.modes).ext_elem
      intro U
      rw [map_zero]
      apply Reference.coord_ιMulti_eq_zero_of_card_ne
      have hu := Finset.card_le_univ U
      rw [Fintype.card_fin] at hu
      change U.card ≠ h.degree
      omega
    change read _ = ExteriorAlgebra.map A (_ • ExteriorAlgebra.ιMulti ℂ h.degree v)
    rw [hz, smul_zero, map_zero]
    unfold read physicalFieldBarePlanarSmoothChart
    exact planarChartOfDegree_readout_eq_zero Γ[T] src κ ρ s hρ hs (Nat.le_of_not_gt hc) _ _

/-- The smooth planar chart represents the signed hard-mask field series
after active projection, with one common support layout for all rows. -/
theorem physicalFieldBarePlanarSmoothChart_hasSum_projected_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m l : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (src : Fin l → Q[T])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) {σ : ℝ} (hσ : 0 ≤ σ)
    (active : Finset (Fin G.modes))
    (hSupport : ∀ j ∈ active, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) j) ≠ 0) :
    let I := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (u : VacuumPlanarTuple T e owner),
      {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let row (i : I) := physicalFieldBarePlanarSmoothChart D β ξ w G S O e i.2.1 i.2.2.1 i.2.2.2.val
      (Nat.sub_add_cancel i.2.2.2.property) src κ ρ s hρ hs
    let reserve (i : I) := ∏ v, Real.exp (σ * (i.2.2.1.val.1 v).edges.card)
    let ψ a x := physicalT3SiteGenerator G (movingNativeChart O) (a,x)
    let A := finiteVolumeActiveModeProjection active
    let read := sourcedJetChartPolynomial Γ[T] src κ ρ s (2 * G.modes) (fun a x => A (ψ a x))
    let word (i : I) := ExteriorAlgebra.map A
      (physicalFieldBarePlanarBBFFactor D β ξ w G S O e i.2.1 i.2.2.1 i.2.2.2.val •
        ExteriorAlgebra.ιMulti ℂ i.2.2.2.val.degree (fun j =>
          physicalFieldBarePlanarRetainedWave G S O 0 (i.2.2.2.val.emitter j).2))
    Summable (fun i => reserve i * ‖row i‖) → HasSum word (read (∑' i, row i)) := by
  intro I row reserve ψ A read word hmass
  have hnorm : Summable (fun i => ‖row i‖) := by
    apply hmass.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    dsimp only [reserve]
    rw [← Real.exp_sum]
    exact Real.one_le_exp (Finset.sum_nonneg fun _ _ => mul_nonneg hσ (Nat.cast_nonneg _))
  let L : SourcedJetChart Γ[T] →L[ℂ] Algebra G.modes :=
    ⟨read, sourcedJetChartPolynomial_continuous Γ[T] src κ ρ s (2 * G.modes) (fun a x => A (ψ a x))⟩
  refine (L.hasSum hnorm.of_norm.hasSum).congr_fun ?_
  intro i
  exact (physicalFieldBarePlanarSmoothChart_projected D β ξ w G S O e
    i.2.1 i.2.2.1 i.2.2.2.val (Nat.sub_add_cancel i.2.2.2.property) src
    κ ρ s hρ hs active hSupport).symm

end TiltedIsing.Impl.RG.Packet3
