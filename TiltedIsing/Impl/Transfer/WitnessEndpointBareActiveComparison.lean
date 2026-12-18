-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareOrdinaryComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveExponent

/-! # The marked bare-shell difference on the physical cutoff support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The summed physical ultraviolet chart and the actual onsite compensation
supply the ordinary inputs to the marked comparison on the next cutoff
support. The covariance and the spatial mark retain their physical character
and compensation, and the single replaced ordinary vertex reads the chart
error directly (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMovingCoordinates.bareMarkedLogOrder_sub_periodized_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n k d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (r : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (terms : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hbulk : M.bulk.initialInteraction.FiniteAt κ ρ (infraredScale M.infrared.shell 0)) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let phase (a : Fin 4) :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹
        else τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hphase (m : ℕ) (a : Fin (m + 2) → JetLeg) (j : Fin (m + 1)) (γ : Γ) :
        ‖phase (a j.succ).1 γ‖ = 1 := by
      have hs (ω : Fin 2) (z : ℤ × ℤ) : ‖τ ω z‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ω) (p ω) z *
          (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
        rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm,
          inv_one, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hs, inv_one]
      · exact hs _ _
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let U := M.bulk.initialInteraction.periodizedChart Γ (fun _ a j => phase (a j.succ).1)
      hphase κ ρ s hκ hρ hs hbulk
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let φ := lastModeSpatialGridMap y (c / rW) (c * rW) out grid p
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let Z := ∑' l, terms l
    (∀ A, Summable (fun l => ‖(monomialBasis n).coord A (log l)‖)) →
    WitnessGridChartBalanced Z →
    (read Z = ∑' l, ExteriorAlgebra.map φ
      (log (l + 1) - grassmannScalarPart n (log (l + 1)) • 1)) →
    let X := Z + lastMode_compensatingChart Γ τ κ ρ s M.physical
    let L := ∑' l, log l
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let V := ExteriorAlgebra.map φ
      (L - grassmannScalarPart n L • 1) + bilinearForm d (Matrix.diagonal a)
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let q (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := Finset.univ.filter (fun i => adaptedInfraredCutoff M.infrared j (q i) ≠ 0)
    let R := finiteVolumeActiveModeProjection (active 1)
    let V' := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s X
    let F' := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod R)
    let A' (root : Fin (r + 1)) (j : ℕ) (i : Fin (r + 1)) :=
      if i = root then Q else if i.val < j then V' else W
    HasDerivAt (fun t : ℂ => ExteriorAlgebra.map R
      (finiteVolumeBBFGridLogCoefficient C LinearMap.id (V + t • Q) (r + 1) -
        finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) (r + 1)))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ root : Fin (r + 1), ∑ i : Fin (r + 1),
        if i = root then 0 else gaussianCovarianceJointCumulant C
          (F' ∘ Function.update (A' root i.val) i
            (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (X - U)))) 0 := by
  intro Γ p τ phase hphase s hs U W rB rW log φ read Z hlog hZ hread X L a V Q g C q active R V' F' A'
  obtain ⟨_, hX, _⟩ :=
    S.matchedOuterChart_activeExponents_of_summable M hT hP hχ cut c out grid κ ρ hρ
      terms hlog hZ hread
  exact (M.bareMarkedLogOrder_sub_periodized_hasDerivAt hT S cut c out outQ grid Y r
    hκ hρ hbulk).2 X hX

end TiltedIsing.Impl.Transfer
