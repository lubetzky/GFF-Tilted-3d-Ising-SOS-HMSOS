-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullGridReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointMovingInitialReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedOrder
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
public import TiltedIsing.Impl.RG.CriticalFlowCausalShells
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # Ordinary vertex replacement in the marked bare matching shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

private theorem markedCumulant_replaceOrdinary {d r : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (V W Q : Algebra d) (root : Fin (r + 1)) :
    let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
    let A (k : ℕ) (i : Fin (r + 1)) := if i = root then Q else if i.val < k then V else W
    let K (X : Fin (r + 1) → Algebra d) := gaussianCovarianceJointCumulant C (F ∘ X)
    K (Function.update (fun _ => V) root Q) - K (Function.update (fun _ => W) root Q) =
      ∑ i : Fin (r + 1), if i = root then 0 else K (Function.update (A i.val) i (V - W)) := by
  intro F A K
  let M := (firstSourceCumulantMultilinear (V := Fin (r + 1))
    (externalCovarianceFunctional C)).compLinearMap (fun _ => F.toLinearMap)
  have hK (X : Fin (r + 1) → Algebra d) : M X = K X :=
    firstSourceCumulantMultilinear_gaussian C (F ∘ X)
  have hzero : A 0 = Function.update (fun _ => W) root Q := by
    funext j
    by_cases hj : j = root
    · subst j
      simp [A]
    · simp [A, hj, Function.update_of_ne]
  have hlast : A (r + 1) = Function.update (fun _ => V) root Q := by
    funext j
    by_cases hj : j = root
    · subst j
      simp [A]
    · simp [A, hj, j.isLt, Function.update_of_ne]
  have htel (B : ℕ → Algebra d) (n : ℕ) :
      (∑ i : Fin n, (B (i.val + 1) - B i.val)) = B n - B 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      abel
  have hsum := htel (K ∘ A) (r + 1)
  simp only [Function.comp_apply] at hsum
  rw [← hzero, ← hlast, ← hsum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = root
  · rw [ite_eq_left hi]
    apply sub_eq_zero.mpr
    apply congrArg K
    funext j
    by_cases hj : j = root
    · simp [A, hj]
    · have hne : j.val ≠ i.val := fun h => hj ((Fin.ext h).trans hi)
      have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [A, hj, hlt]
  · rw [ite_eq_right hi]
    have hstep (X : Algebra d) :
        Function.update (A i.val) i X = fun j =>
          if j = i then X else A (i.val + 1) j := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp [A, hj, hlt, Function.update_of_ne]
    have hV : Function.update (A i.val) i V = A (i.val + 1) := by
      rw [hstep]
      funext j
      split_ifs with hj
      · subst j
        simp [A, hi]
      · rfl
    have hW : Function.update (A i.val) i W = A i.val := by
      have hw : A i.val i = W := by simp [A, hi]
      rw [← hw, Function.update_eq_self]
    change K (A (i.val + 1)) - K (A i.val) = _
    calc
      K (A (i.val + 1)) - K (A i.val) =
          M (Function.update (A i.val) i V) - M (Function.update (A i.val) i W) := by
        rw [hK, hK, hV, hW]
      _ = M (Function.update (A i.val) i (V - W)) :=
        ((M.toLinearMap (A i.val) i).map_sub V W).symm
      _ = _ := hK _

set_option backward.isDefEq.respectTransparency false in
private theorem markedShellOrder_sub_hasDerivAt {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (V W Q : Algebra d) (r : ℕ) :
    let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
    let A (root : Fin (r + 1)) (j : ℕ) (i : Fin (r + 1)) :=
      if i = root then Q else if i.val < j then V else W
    HasDerivAt (fun t : ℂ =>
      finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (r + 1) -
        finiteVolumeBBFGridLogCoefficient C P (W + t • Q) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ root : Fin (r + 1), ∑ i : Fin (r + 1),
        if i = root then 0 else gaussianCovarianceJointCumulant C
          (F ∘ Function.update (A root i.val) i (V - W))) 0 := by
  intro F A
  have hV := witnessEndpoint_shellGridLogOrder_hasDerivAt C P V Q r
  have hW := witnessEndpoint_shellGridLogOrder_hasDerivAt C P W Q r
  refine (hV.sub hW).congr_deriv ?_
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun root _ => markedCumulant_replaceOrdinary C P V W Q root

private theorem gridLogCoefficient_projected_eq_of_activeReadout {d : ℕ}
    (S T : Finset (Fin d)) (hTS : T ⊆ S) (g : Fin d → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0) (V X : Algebra d) (n : ℕ)
    (hX : ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) V) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection T)
        (finiteVolumeBBFGridLogCoefficient (Matrix.diagonal g) LinearMap.id V n) =
      finiteVolumeBBFGridLogCoefficient (Matrix.diagonal g) (finiteVolumeActiveModeProjection T) X n := by
  let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
  let R := finiteVolumeActiveModeProjection T
  let N (A : Algebra d) :=
    firstSourceExternalMomentSeries
      ((externalCovarianceFunctional (Matrix.diagonal g)).comp
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod
          LinearMap.id)).toLinearMap) A
  unfold finiteVolumeBBFGridLogCoefficient
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext m
  rw [PowerSeries.coeff_map]
  change ExteriorAlgebra.map R (PowerSeries.coeff m (N V)) = _
  simp only [N, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, map_smul,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  congr 1
  change ExteriorAlgebra.map R
      (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id (V ^ m)) =
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id R (X ^ m)
  have hread (A : Algebra d) := projectedShellMoment_eq_of_subset S T hTS g hg 1 A
  simp only [one_smul] at hread
  rw [hread]
  change finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id R (P (V ^ m)) =
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id R (X ^ m)
  have hpow : P (V ^ m) = P (X ^ m) := by rw [map_pow, map_pow, ← hX]
  rw [hpow]
  -- With the outgoing projection already applied, the same covariance
  -- restriction can be used on the chart itself.
  rw [← finiteVolumeShellMoment_diagonal_project_noise S g hg R (X ^ m),
    ← finiteVolumeShellMoment_diagonal_project_noise S g hg R (P (X ^ m)),
    ← finiteVolumeShellMoment_restrict]
  rw [finiteVolumeActiveModeProjection_comp S S (fun _ hi => hi),
    finiteVolumeActiveModeProjection_comp S T hTS]

set_option backward.isDefEq.respectTransparency false in
/-- Compare the actual compensated bare-shell derivative with the derivative
on the twisted periodization of the matched incoming interaction. Both
logarithms use the same physical covariance and the same marked insertion.
Each summand has one ordinary input equal to the ultraviolet discrepancy,
leaving the distinguished input available for the anchored estimate.
On the next cutoff support, any quotient chart with the actual outer
readout gives the same differentiated logarithm, with the ordinary
error read from the difference of the chart polynomials
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMatchedDispersion.bareMarkedLogOrder_sub_periodized_hasDerivAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n k d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (r : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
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
    let L := ∑' j, S.ultravioletSiteLog β ξ hT cut c out j
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let V := ExteriorAlgebra.map (lastModeSpatialGridMap y (c / rW) (c * rW) out grid p)
      (L - grassmannScalarPart n L • 1) + bilinearForm d (Matrix.diagonal a)
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let F := ExteriorAlgebra.map
      ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod LinearMap.id)
    let A (root : Fin (r + 1)) (j : ℕ) (i : Fin (r + 1)) :=
      if i = root then Q else if i.val < j then V else W
    HasDerivAt (fun t : ℂ =>
      finiteVolumeBBFGridLogCoefficient C LinearMap.id (V + t • Q) (r + 1) -
        finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ root : Fin (r + 1), ∑ i : Fin (r + 1),
        if i = root then 0 else gaussianCovarianceJointCumulant C
          (F ∘ Function.update (A root i.val) i (V - W))) 0 ∧
    ∀ X : FiniteVolumeJetChart Γ,
      let q (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
      let active (j : ℕ) := Finset.univ.filter (fun i => adaptedInfraredCutoff M.infrared j (q i) ≠ 0)
      let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active 0))
      let R := finiteVolumeActiveModeProjection (active 1)
      let V' := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s X
      P V' = P V →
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
  intro Γ p τ phase hphase s hs U W rB rW L a V Q g C F A
  refine ⟨markedShellOrder_sub_hasDerivAt C LinearMap.id V W Q r, ?_⟩
  intro X q active P R V' hX F' A'
  have ha (j : ℕ) (i : Fin d) :
      i ∈ active j ↔ adaptedInfraredCutoff M.infrared j (q i) ≠ 0 := by simp [active]
  have hsub : active 1 ⊆ active 0 := by
    intro i hi
    exact (ha 0 i).mpr fun hz => (ha 1 i).mp hi
      (adaptedCutoff_eq_zero_at_succ M.infrared 0 (q i) hz)
  have hz (i : Fin d) (hi : i ∉ active 0) : g (grid i).1 (q i) = 0 := by
    have hz₀ := not_ne_iff.mp (mt (ha 0 i).mpr hi)
    have hz₁ := adaptedCutoff_eq_zero_at_succ M.infrared 0 (q i) hz₀
    rw [show g = criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false from rfl, criticalMatchingShell_halfCutoff]
    simp [adaptedInfraredShellCutoff, hz₀, hz₁]
  have heq (t : ℂ) :
      ExteriorAlgebra.map R
        (finiteVolumeBBFGridLogCoefficient C LinearMap.id (V + t • Q) (r + 1) -
          finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) (r + 1)) =
        finiteVolumeBBFGridLogCoefficient C R (V' + t • Q) (r + 1) -
          finiteVolumeBBFGridLogCoefficient C R (W + t • Q) (r + 1) := by
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (gridLogCoefficient_projected_eq_of_activeReadout _ _ hsub _ hz _ _ _
        (by change P (V' + t • Q) = P (V + t • Q); rw [map_add, map_add, hX]))
      (gridLogCoefficient_projected_eq_of_activeReadout _ _ hsub _ hz _ _ _ rfl)
  have h := markedShellOrder_sub_hasDerivAt C R V' W Q r
  have herr : finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (X - U) = V' - W := by
    have hadd := finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ s (X - U) U
    rw [sub_add_cancel] at hadd
    exact eq_sub_iff_add_eq.mpr hadd.symm
  rw [herr]
  exact (funext heq).symm ▸ h

end TiltedIsing.Impl.Transfer
