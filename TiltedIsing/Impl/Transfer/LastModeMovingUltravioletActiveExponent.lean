-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletMatchedInput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # The actual compensated ultraviolet input on the cutoff support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- On the outer cutoff support, the summed physical ultraviolet chart
and onsite jet have exactly the exponent of the moving first integration.
This is the initial condition for the active-field causal history, with
the unprojected chart and its norm still available for BBF estimates
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.matchedOuterChart_activeExponents_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (cut : TorusFirstStepCutoff) (c : ℝ) {d m : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ : ℝ) (hρ : 0 < ρ)
    (terms : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let s := infraredScale M.infrared.shell 0
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i : Fin m => adaptedInfraredCutoff M.infrared 0 (q i) ≠ 0)
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let V := ∑' r, terms r
    (∀ A, Summable (fun r => ‖(monomialBasis d).coord A (log r)‖)) →
    WitnessGridChartBalanced V →
    (read V = ∑' r, ExteriorAlgebra.map φ
      (log (r + 1) - grassmannScalarPart d (log (r + 1)) • 1)) →
    let W := ∑' r, log r
    let U := V + lastMode_compensatingChart Γ τ κ ρ s M.physical
    let a j := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid j).2⁻¹)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    WitnessGridChartBalanced U ∧
      project (read U) =
        project (ExteriorAlgebra.map φ (W - grassmannScalarPart d W • 1) +
          bilinearForm m (Matrix.diagonal a)) ∧
      ‖U‖ ≤ ‖V‖ + 2 * ρ ^ 2 * (‖M.physical.y.1‖ +
        ‖M.physical.y.2.1‖ + ‖M.physical.y.2.2‖) := by
  intro Γ p τ s q active log φ read V hlog hV hread W U a project
  let e : Fin (Fintype.card {i // i ∈ active}) ↪ Fin m :=
    (Fintype.equivFin {i // i ∈ active}).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i : Fin (Fintype.card {i // i ∈ active})) : e i ∈ active :=
    ((Fintype.equivFin {i // i ∈ active}).symm i).property
  have hactive (i : Fin (Fintype.card {i // i ∈ active})) :
      0 < adaptedInfraredCutoff M.infrared 0 (q (e i)) := by
    have hn : adaptedInfraredCutoff M.infrared 0 (q (e i)) ≠ 0 :=
      (Finset.mem_filter.mp (he i)).2
    exact lt_of_le_of_ne (lastMode_adaptedCutoff_bounds M.infrared 0 (q (e i))).1 hn.symm
  obtain ⟨hU, hEq, hnorm⟩ :=
    S.matchedOuterChart_of_summable M hT hP hχ cut c out grid e κ ρ hρ terms hactive hlog hV hread
  have hset : Finset.univ.image e = active := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact he j
    · intro hi
      exact Finset.mem_image.mpr ⟨Fintype.equivFin _ ⟨i, hi⟩, Finset.mem_univ _, by
        simp [e]⟩
  have hp := lastModeGridRestriction_comp_inclusion e e.injective
  rw [hset] at hp
  refine ⟨hU, ?_, hnorm⟩
  dsimp only [project]
  rw [← hp, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply, hEq]

end TiltedIsing.Impl.Transfer
