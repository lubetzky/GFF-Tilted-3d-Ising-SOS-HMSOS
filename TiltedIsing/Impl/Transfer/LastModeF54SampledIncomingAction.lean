-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberPrefix
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledChartHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import Mathlib.Tactic

/-! # The scalar-free ordinary action on the matched incoming charts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

/-- The shell covariance, field change and incoming correction on the
shifted grid of the ordinary sampled history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastModeSampledIncomingShells
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (θ : AddChar HexCoord ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    HmsosCanonicalSampledShells d :=
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
  { active j := coefficientRgRetainedCutoffModes D j q
    eigenvalue j i := g j (grid i).1 (q i)
    fieldScale j := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    kinetic
      | 0 => 0
      | j + 1 => Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (q i) }

/-- Read the matched kinetic correction in the incoming shell units.
The initial compensation is already included in the ultraviolet seed. -/
@[expose] noncomputable def lastModeSampledIncomingCorrection
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) (hτ : ∀ ν x, ‖τ ν x‖ = 1)
    (κ ρ : ℝ) (hρ : 0 < ρ) : ℕ → FiniteVolumeJetChart Γ
  | 0 => 0
  | j + 1 =>
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let s := infraredScale D.shell (j + 1)
    witnessGridChartAlternating Γ τ hτ κ ρ s hρ
      (div_pos D.shell.dStar.property (by positivity))
      (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s
        ((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def incomingReadoutCLM
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar HexCoord ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ) :
    FiniteVolumeJetChart Γ →L[ℂ] Algebra d :=
  ∑ b, (finiteVolumeJetChartCoefficientCLM Γ κ ρ s p
    (M := Fin 4 × AddChar (HexCoord ⧸ Γ) ℂ) Prod.fst
    (fun x => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor x.1, x.2))
    (fun x => finiteVolumeBBFGridField Γ grid x.1 x.2)
    (fun k => (Fintype.card (HexCoord ⧸ Γ) : ℂ) / ((k + 2).factorial : ℂ))
    LinearMap.id b).smulRight (monomialBasis d b)

set_option backward.isDefEq.respectTransparency false in
private theorem incomingReadoutCLM_apply
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar HexCoord ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (u : FiniteVolumeJetChart Γ) :
    incomingReadoutCLM Γ p τ grid κ ρ s u =
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u := by
  simp only [incomingReadoutCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    finiteVolumeJetChartCoefficientCLM_apply, ExteriorAlgebra.map_id, AlgHom.id_apply,
    finiteVolumeBBFGridChartPolynomial, Module.Basis.coord_apply]
  exact (monomialBasis d).sum_repr _

set_option backward.isDefEq.respectTransparency false in
private theorem incomingCorrection_readout
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (θ : AddChar HexCoord ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ : ℝ) (hρ : 0 < ρ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) (j : ℕ),
      let G := lastModeSampledIncomingShells D H Γ θ grid
      let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
      let A := lastModeSampledIncomingCorrection D H Γ τ hτ κ ρ hρ j
      WitnessGridChartBalanced A ∧
        E (bilinearForm d (G.kinetic j)) = E
          (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (infraredScale D.shell j) A) := by
  intro τ hτ j G E A
  cases j with
  | zero =>
    have hA : A = 0 := rfl
    refine ⟨by simp [hA, WitnessGridChartBalanced], ?_⟩
    rw [hA, ← incomingReadoutCLM_apply, map_zero (incomingReadoutCLM Γ D.shell.p τ grid κ ρ
      (infraredScale D.shell 0))]
    have hk : G.kinetic 0 = 0 := rfl
    simp [hk, bilinearForm]
  | succ j =>
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let a := (R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let K := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s a
    obtain ⟨hb, _, he⟩ :=
      lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) a
    refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ s hρ hs K hb, ?_⟩
    have halt := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
      s hρ hs K ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs K).mp hb) hτ
    change E (bilinearForm d (G.kinetic (j + 1))) = E
      (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s
        (witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs K))
    rw [halt]
    exact he.symm

set_option backward.isDefEq.respectTransparency false in
/-- The connected action and its corrected input are the active readouts of
the ordinary chart history, up through the finite stop. The proof uses
the signed positive-degree shell sums and the scalar order sums separately. -/
theorem lastMode_sampledIncomingAction_of_chartHistory
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (θ : AddChar HexCoord ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ cΓ : ℝ) (hρ : 0 < ρ) (hcΓ : 0 < cΓ)
    (U₀ : FiniteVolumeJetChart Γ) (shift : ℕ → FiniteVolumeJetChart Γ)
    (J : ℕ) (seed : Algebra d) (hseedNil : IsNilpotent seed) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, 0 < R.Z j) →
    let G := lastModeSampledIncomingShells D H Γ θ grid
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ hτ : ∀ ν x, ‖τ ν x‖ = 1,
    let s := infraredScale D.shell
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let A := lastModeSampledIncomingCorrection D H Γ τ hτ κ ρ hρ
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cΓ) hρ hs ζ A shift U₀
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let order j r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) cΓ hρ (hs j)
      (ζ j) (U j + A j) r
    let log j r := finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid (g j)) (G.fieldScale j • LinearMap.id)
      (read j (U j + A j)) r
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) →
    (∀ j < J, Summable (fun r => ‖order j r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d (log j r)‖)) →
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    E 0 (NormedSpace.exp seed) = E 0 (IsNilpotent.exp (read 0 U₀)) →
    (∀ j ≤ J, E j (G.action seed j) = E j (read j (U j))) ∧
    (∀ j < J, E j (G.action seed j + bilinearForm d (G.kinetic j)) = E j (read j (U j + A j))) := by
  intro R hZ G g ζ τ hτ s hs A U E read order log hBal hOrder hVac hShift hSeed
  let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
  have hnext (j : ℕ) : G.active (j + 1) ⊆ G.active j :=
    coefficientRgRetainedCutoffModes_succ_subset D j q
  have hg (j : ℕ) (i : Fin d) (hi : i ∉ G.active j) : G.eigenvalue j i = 0 := by
    have hz : adaptedInfraredCutoff D j (q i) = 0 := by simpa [G, lastModeSampledIncomingShells,
      coefficientRgRetainedCutoffModes, q, τ] using hi
    cases j with
    | zero =>
      change criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
        (grid i).1 (q i) = 0
      rw [criticalMatchingShell_halfCutoff]
      simp [adaptedInfraredShellCutoff, hz, adaptedCutoff_eq_zero_at_succ D 0 (q i) hz]
    | succ j =>
      change criticalAbsorbedShell (criticalHalfCutoff D) j (R.Z j) (R.z (j + 1))
        false (grid i).1 (q i) = 0
      rw [criticalAbsorbedShell_halfCutoff, criticalAbsorbedShell]
      exact jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero D (j + 1) _ _ _ _ _ _ hz
  have hCorr (j : ℕ) := incomingCorrection_readout D H Γ θ hθ grid κ ρ hρ hτ j
  have hcorrect (j : ℕ) (h : E j (G.action seed j) = E j (read j (U j))) :
      E j (G.action seed j + bilinearForm d (G.kinetic j)) = E j (read j (U j + A j)) := by
    rw [show read j (U j + A j) = _ from
      finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s j) _ _,
      map_add, map_add, h, (hCorr j).2]
  have ht (j : ℕ) : (G.fieldScale j) ^ 2 = (ζ j)⁻¹ := by
    rw [show ζ j = _ from lastMode_prescribedRatio_eq_of_referenceRecursion R hZ j, inv_div]
    change (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hZ j).le (hZ _).le), Complex.ofReal_div]
  have hAction (j : ℕ) (hj : j ≤ J) : E j (G.action seed j) = E j (read j (U j)) := by
    induction j with
    | zero =>
      have hu := (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid κ ρ
        (s 0) hρ (hs 0) U₀ (hBal 0 hj)).2
      rw [firstBulkNormedExp_eq_nilpotentExp _ hseedNil, IsNilpotent.map_exp hseedNil,
        IsNilpotent.map_exp hu] at hSeed
      exact (finiteVolumeConnectedInteraction_nilpotentExp _ (hseedNil.map (E 0))).symm.trans
        ((congrArg finiteVolumeConnectedInteraction hSeed).trans
          (finiteVolumeConnectedInteraction_nilpotentExp _ (hu.map (E 0))))
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      let c := grassmannScalarPart d
      let L r := G.logOrder j (G.action seed j) r
      let F := incomingReadoutCLM Γ D.shell.p τ grid κ ρ (s j / 2)
      let normRead := (E (j + 1)).toLinearMap.toContinuousLinearMap.comp F
      have hInput := hcorrect j (ih hj'.le)
      have hL (r : ℕ) : L r = E (j + 1) (log j r) := by
        have hp := sampledGridLog_project (G.active j) (G.active (j + 1)) (hnext j)
          (G.eigenvalue j) (hg j) (G.fieldScale j) (read j (U j + A j)) r
        change E (j + 1) (log j r) =
          finiteVolumeBBFGridLogCoefficient (Matrix.diagonal (G.eigenvalue j))
            (G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1)))
            (E j (read j (U j + A j))) r at hp
        rw [hp, ← hInput]
        change firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (G.expectation j).toLinearMap
            (G.action seed j + bilinearForm d (G.kinetic j))) r =
          firstSourceOrdinaryLogCoefficient
            (firstSourceExternalMomentSeries (G.expectation j).toLinearMap
              (E j (G.action seed j + bilinearForm d (G.kinetic j)))) r
        congr 1
        ext n
        simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
        let x := (G.action seed j + bilinearForm d (G.kinetic j)) ^ n
        change (↑n.factorial : ℂ)⁻¹ • G.expectation j x =
          (↑n.factorial : ℂ)⁻¹ • G.expectation j (E j x)
        exact congrArg ((↑n.factorial : ℂ)⁻¹ • ·)
          (G.expectation_project j (hnext j) (hg j) x).symm
      have he (r : ℕ) : L r = normRead (order j r) + c (log j r) • 1 := by
        have h := finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum Γ D.shell.p θ hθ
          (g j) grid site κ ρ (s j) cΓ hρ (hs j) hcΓ (ζ j) (G.fieldScale j) (ht j)
          (U j + A j) ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j) _).mp
            ((hBal j hj'.le).add (hCorr j).1)) r
        rw [hL]
        nth_rw 1 [show log j r = _ from h]
        rw [map_add, map_smul, map_one, ← incomingReadoutCLM_apply]
        rfl
      have hv : Summable (fun r => c (log j r) • (1 : Algebra d)) :=
        (hVac j hj').of_norm.smul_const _
      have hSum : ∑' r, L r = normRead (∑' r, order j r) + (∑' r, c (log j r)) • 1 := by
        simp_rw [he]
        rw [((hOrder j hj').of_norm.mapL normRead).tsum_add hv,
          normRead.map_tsum (hOrder j hj').of_norm, (hVac j hj').of_norm.tsum_smul_const]
      let raw := ∑' r, order j r
      have hRaw : WitnessGridChartBalanced raw :=
        witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j) cΓ hρ (hs j) (ζ j) (U j + A j)
          ((hBal j hj'.le).add (hCorr j).1) (hOrder j hj').of_norm
      have hRead : E (j + 1) (read (j + 1) (U (j + 1))) = normRead raw := by
        let alt := witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) raw
        change E (j + 1) (read (j + 1) (alt + shift j)) = _
        rw [show read (j + 1) (alt + shift j) = _ from
          finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s (j + 1)) _ _,
          map_add, hShift j hj', add_zero]
        have hAlt : read (j + 1) alt = finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ
            (s j / 2) raw := by
          dsimp only [read, s]
          rw [infraredScale_succ]
          exact witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ (s j / 2)
            hρ (half_pos (hs j)) raw
            ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j / 2) hρ (half_pos (hs j)) _).mp hRaw) hτ
        change E (j + 1) (read (j + 1) alt) = _
        rw [hAlt, ← incomingReadoutCLM_apply]
        rfl
      have hc : c (normRead raw) = 0 := by
        rw [← hRead, grassmannScalarPart_exteriorMap]
        have hn := (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid κ ρ
          (s (j + 1)) hρ (hs (j + 1)) _ (hBal (j + 1) hj)).2
        rw [grassmannScalarPart_eq_augmentation]
        exact isNilpotent_iff_eq_zero.mp (hn.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ))
      have hOne : c (1 : Algebra d) = 1 := by
        change grassmannScalarPart d 1 = 1
        rw [grassmannScalarPart_eq_augmentation]
        exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
      change E (j + 1) ((∑' r, L r) - c (∑' r, L r) • 1) = _
      rw [hSum, map_add c, map_smul c, hc, hOne, smul_eq_mul, mul_one, zero_add,
        add_sub_cancel_right]
      rw [← hRead]
      let P := finiteVolumeActiveModeProjection (G.active (j + 1))
      change ExteriorAlgebra.map P (ExteriorAlgebra.map P _) = ExteriorAlgebra.map P _
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        finiteVolumeActiveModeProjection_comp _ _ (fun _ h => h)]
  exact ⟨hAction, fun j hj => hcorrect j (hAction j hj.le)⟩

end TiltedIsing.Impl.Transfer
