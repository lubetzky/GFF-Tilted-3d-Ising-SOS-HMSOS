-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
public import TiltedIsing.Impl.Transfer.WitnessEndpointCausalChartUnits
import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedResummation
import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedOrder
import TiltedIsing.Impl.Transfer.WitnessEndpointStoppedScalarGeometric
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Group.Commute.Units
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedHistoryParity
import TiltedIsing.Impl.Transfer.WitnessEndpointBareScalarQuotient
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # The actual marked quotient on the sampled chart history -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledGridLog_project {d : ℕ}
    (S T : Finset (Fin d)) (hTS : T ⊆ S) (g : Fin d → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0) (t : ℂ) (V : Algebra d) (n : ℕ) :
    let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
    let r := finiteVolumeActiveModeProjection T
    let R := ExteriorAlgebra.map r
    let C := Matrix.diagonal g
    R (finiteVolumeBBFGridLogCoefficient C (t • LinearMap.id) V n) =
      finiteVolumeBBFGridLogCoefficient C (t • r) (P V) n := by
  intro P r R C
  let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
  let H (f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :=
    (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod f)).toLinearMap
  change R (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (H f) V) n) =
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (H (t • r)) (P V)) n
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext m
  rw [PowerSeries.coeff_map]
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_smul, H, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  congr 1
  change R (finiteVolumeShellMoment C LinearMap.id f (V ^ m)) =
    finiteVolumeShellMoment C LinearMap.id (t • r) ((P V) ^ m)
  rw [← map_pow]
  exact projectedShellMoment_eq_of_subset S T hTS g hg t (V ^ m)

/-- Sum an absolute scalar-order majorant after identifying the full shell
increment with the active quotient. The scalar readout is unchanged by the
outgoing projection (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledIncrement_eq_tsum_of_majorant {d : ℕ}
    (E : Algebra d →ₐ[ℂ] Algebra d)
    (hE : ∀ W, grassmannScalarPart d (E W) = grassmannScalarPart d W)
    (full : ℂ) (mark unprojected : ℕ → Algebra d)
    (hproject : ∀ r, mark r = E (unprojected r))
    (hresum : Summable (fun r => ‖grassmannScalarPart d (mark r)‖) →
      full = ∑' r, grassmannScalarPart d (mark r))
    (M : ℕ → ℝ) (hM : Summable M)
    (hbound : ∀ r, ‖grassmannScalarPart d (unprojected r)‖ ≤ M r) :
    full = ∑' r, grassmannScalarPart d (unprojected r) ∧ ‖full‖ ≤ ∑' r, M r := by
  have hscalar (r : ℕ) : grassmannScalarPart d (mark r) =
      grassmannScalarPart d (unprojected r) := by rw [hproject, hE]
  have hsum : Summable (fun r => ‖grassmannScalarPart d (unprojected r)‖) :=
    hM.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have hmarkSum : Summable (fun r => ‖grassmannScalarPart d (mark r)‖) := by
    simpa only [hscalar] using hsum
  have heq : full = ∑' r, grassmannScalarPart d (unprojected r) := by
    simpa only [hscalar] using hresum hmarkSum
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hbound hM)

set_option backward.isDefEq.respectTransparency false in
/-- The stopped endpoint follows the sampled chart on the progressively
active fields. Its denominator is a unit on every actual shell, and
the scalar of the stopped endpoint sums the same projected quotients
that give the scalar-free outgoing endpoint (the proof of Lemma 5.47 [`lem:one-insertion-rg`]).
The bare shell enters with its own vacuum multiplier. Absolute
summability of the full marked logarithm also identifies the outgoing
scalar-free polynomial with the centered series on the same active chart.
Each order can be evaluated before the outgoing projection using any spatial
representative of the marked input that agrees on the incoming active modes.
The unmarked readout at the stop records the same chart and accumulated
vacuum needed for the terminal marked quotient. Each sampled scalar
increment agrees separately with the full Gaussian shell increment.
An absolutely summable bound on the unprojected scalar readouts of any
representative on the incoming active modes bounds that full increment.
Geometric shell bounds therefore also bound the accumulated scalar at the stop.
The outgoing absolute log summability, incoming compensated exponential,
and marked commutation are exposed for the iteration on this prefix. -/
theorem witnessEndpoint_sampledChartHistory_activeRecursion_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A shift : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (J : ℕ)
    (active : ℕ → Finset (Fin d)) (actualCorrection : ℕ → Algebra d)
    (bare Q₀ : Algebra d) (bareLog : ℂ) (hBareEven : GrassmannEven bare)
    (hQ₀ : GrassmannEven Q₀)
    (hactive : ∀ j < J, active (j + 1) ⊆ active j)
    (hJet : ∀ j < J, GrassmannEven (actualCorrection j) ∧ IsNilpotent (actualCorrection j))
    (hU₀ : WitnessGridChartBalanced U₀)
    (hA : ∀ j < J, WitnessGridChartBalanced (A j))
    (hshift : ∀ j < J, WitnessGridChartBalanced (shift j)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let eigen j i := g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))
    let C j := Matrix.diagonal (eigen j)
    let read j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift U₀
    let order j r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j) r
    let vacuum j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (t j • LinearMap.id) (read j (U j + A j)) r)
    (∀ j < J, ∀ i, i ∉ active j → eigen j i = 0) →
    (∀ j < J, Summable (fun r => ‖order j r‖)) →
    (∀ j < J, Summable (fun r => ‖vacuum j r‖)) →
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    (∀ j < J, E j (actualCorrection j) = E j (read j (A j))) →
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Y j := IsNilpotent.exp (read j (U j))
    E 0 bare = Complex.exp bareLog • E 0 (Y 0) →
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f actualCorrection bare
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f actualCorrection bare Q₀
    let G j := finiteVolumeShellMoment (C j) LinearMap.id
      (t j • finiteVolumeActiveModeProjection (active (j + 1)))
    let X j := E j (IsNilpotent.exp (read j (U j + A j)))
    let step j := Ring.inverse (G j (X j)) * G j (E j (R j) * X j)
    let V j := E j (read j (U j + A j))
    let P j := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let lift j := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (P j))
    let mark j r := ((r + 1).factorial : ℂ)⁻¹ •
      ∑ i : Fin (r + 1), gaussianCovarianceJointCumulant (C j)
        (fun k => lift j (Function.update (fun _ => V j) i (E j (R j)) k))
    let unprojectedMark j (Q : Algebra d) r :=
      let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
      ((r + 1).factorial : ℂ)⁻¹ • ∑ i : Fin (r + 1), gaussianCovarianceJointCumulant (C j)
        (fun k => F (Function.update (fun _ => read j (U j + A j)) i Q k))
    let increment j :=
      let ι := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
      grassmannScalarPart d (witnessEndpointGaussianStep (C j) ι
        (ι (Z j * IsNilpotent.exp (actualCorrection j))) (R j))
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j)
      (Z j * IsNilpotent.exp (actualCorrection j)))) ∧
    (∀ j < J, E (j + 1) (R (j + 1)) = step j - grassmannScalarPart d (step j) • 1) ∧
    grassmannScalarPart d (witnessEndpointShellHistory C (fun _ => LinearMap.id)
      f actualCorrection bare Q₀ J) =
      grassmannScalarPart d Q₀ + ∑ j ∈ Finset.range J, grassmannScalarPart d (step j) ∧
    (∀ j < J,
      (Summable (fun r => ‖grassmannScalarPart d (mark j r)‖) →
        grassmannScalarPart d (step j) = ∑' r, grassmannScalarPart d (mark j r)) ∧
      (Summable (fun r => ‖mark j r‖) →
        let L := ∑' r, mark j r
        E (j + 1) (R (j + 1)) = L - grassmannScalarPart d L • 1) ∧
      ∀ Q : Algebra d, E j Q = E j (R j) →
        ∀ r, mark j r = E (j + 1) (unprojectedMark j Q r)) ∧
    (∀ j ≤ J, GrassmannEven (Z j)) ∧
    E J (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f actualCorrection bare J) =
      Complex.exp (bareLog + ∑ j ∈ Finset.range J, ∑' r, vacuum j r) • E J (Y J) ∧
    (∀ j < J, increment j = grassmannScalarPart d (step j)) ∧
    (∀ j < J, ∀ Q : Algebra d, E j Q = E j (R j) →
      ∀ M : ℕ → ℝ, Summable M →
        (∀ r, ‖grassmannScalarPart d (unprojectedMark j Q r)‖ ≤ M r) →
        increment j = ∑' r, grassmannScalarPart d (unprojectedMark j Q r) ∧
        ‖increment j‖ ≤ ∑' r, M r) ∧
    (∀ (Q : ℕ → Algebra d) (M : ℕ → ℕ → ℝ) (b rate : ℝ),
      0 ≤ b → 0 ≤ rate → rate < 1 →
      (∀ j < J, E j (Q j) = E j (R j)) →
      (∀ j < J, Summable (M j)) →
      (∀ j < J, ∀ r, ‖grassmannScalarPart d (unprojectedMark j (Q j) r)‖ ≤ M j r) →
      (∀ j < J, (∑' r, M j r) ≤ b * rate ^ j) →
      ‖grassmannScalarPart d (witnessEndpointShellHistory C (fun _ => LinearMap.id)
        f actualCorrection bare Q₀ J) - grassmannScalarPart d Q₀‖ ≤ b / (1 - rate)) ∧
    (∀ j < J, WitnessGridChartBalanced (U j + A j) ∧
      Commute (V j) (E j (R j)) ∧
      (∃ μ : ℂ, μ ≠ 0 ∧
        E j (Z j * IsNilpotent.exp (actualCorrection j)) = μ • NormedSpace.exp (V j)) ∧
      Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j) (P j) (V j) r‖)) := by
  intro τ hτ eigen C read E U order vacuum hg horder hvac hzero hcorr f Y hbare Z R G X step V P lift mark unprojectedMark increment
  obtain ⟨hbal, hsteps⟩ := lastMode_sampledChartHistory_activeSteps_of_summable
    Γ p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ hhalf ζ t ht A shift U₀ J
    active actualCorrection hactive (fun j hj => (hJet j hj).2) hU₀ hA hshift hτ
    hg horder hvac hzero hcorr
  have hpositive (j : ℕ) (hj : j ≤ J) :=
    witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j) _ (hbal j hj)
  have hY (j : ℕ) (hj : j ≤ J) : grassmannScalarPart d (Y j) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp (read j (U j))) = _
    rw [IsNilpotent.map_exp (hpositive j hj).2,
      isNilpotent_iff_eq_zero.mp ((hpositive j hj).2.map
        (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)), IsNilpotent.exp_zero]
  obtain ⟨hZ, hunit⟩ := witnessEndpoint_causalHistory_units_of_activeChartSteps
    active eigen t actualCorrection bare Y bareLog (fun j => ∑' r, vacuum j r) J
    hactive hg hBareEven hJet hY hbare hsteps
  obtain ⟨hR, hsR⟩ := witnessEndpoint_causalHistory_activeRecursion_of_units
    active eigen t actualCorrection bare Q₀ J hactive hg hunit
  let z (j : ℕ) := if j = 0 then Complex.exp bareLog else (1 : ℂ)
  have hX (j : ℕ) (hj : j < J) :
      E j (Z j * IsNilpotent.exp (actualCorrection j)) = z j • X j := by
    have hZj : E j (Z j) = z j • E j (Y j) := (hZ j hj.le).2
    have hA' := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j)
      hρ (hs j) _ (hA j hj)).2
    have hExp : IsNilpotent.exp (read j (U j + A j)) =
        Y j * IsNilpotent.exp (read j (A j)) := by
      rw [show read j (U j + A j) = read j (U j) + read j (A j) from
        finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s j) _ _]
      exact IsNilpotent.exp_add_of_commute ((hpositive j hj.le).1.commute _)
        (hpositive j hj.le).2 hA'
    have hmaps : E j (IsNilpotent.exp (actualCorrection j)) =
        E j (IsNilpotent.exp (read j (A j))) := by
      dsimp only [E]
      rw [IsNilpotent.map_exp (hJet j hj).2, IsNilpotent.map_exp hA']
      exact congrArg IsNilpotent.exp (hcorr j hj)
    rw [map_mul, hZj, hmaps, smul_mul_assoc, ← map_mul]
    exact congrArg (fun V => z j • E j V) hExp.symm
  have hscale (j : ℕ) (hj : j < J) :
      Ring.inverse (G j (E j (Z j * IsNilpotent.exp (actualCorrection j)))) *
        G j (E j (R j) * E j (Z j * IsNilpotent.exp (actualCorrection j))) = step j := by
    have hz : z j ≠ 0 := by
      dsimp only [z]
      split
      · exact Complex.exp_ne_zero _
      · exact one_ne_zero
    have hc := (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (Algebra d))
    have hlinear (u : ℂ) (V : Algebra d) : G j (u • V) = u • G j V := by
      simp only [G, finiteVolumeShellMoment, map_smul]
    rw [hX j hj, mul_smul_comm, hlinear, hlinear, Algebra.smul_def, Algebra.smul_def,
      Ring.inverse_mul (Or.inl hc), mul_assoc, Ring.inverse_mul_cancel_left _ _ hc]
  have hVExp (j : ℕ) (hj : j < J) : X j = NormedSpace.exp (V j) := by
    have hnil := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j)
      hρ (hs j) _ ((hbal j hj.le).add (hA j hj))).2
    change E j (IsNilpotent.exp (read j (U j + A j))) = _
    rw [IsNilpotent.map_exp hnil, endpoint_exp_eq_nilpotent_exp _ (hnil.map (E j))]
  have hVCommute (j : ℕ) (hj : j < J) : Commute (V j) (E j (R j)) := by
    have hEven := witnessEndpoint_scalarFreeHistory_even_of_units
      C (fun _ => LinearMap.id) f actualCorrection bare Q₀ hQ₀ J
      (fun k hk => (hZ k hk.le).1) (fun k hk => ⟨(hJet k hk).2, (hJet k hk).1, hunit k hk⟩)
    have hRet : GrassmannEven (E j (R j)) := by
      rw [grassmannEven_iff_parityMap]
      change parityMap _ (ExteriorAlgebra.map _ (R j)) = _
      rw [parityMap_exteriorMap, (grassmannEven_iff_parityMap _).mp (hEven j hj.le)]
    exact (hRet.commute _).symm
  have hLog (j : ℕ) (hj : j < J) :
      Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j) (P j) (V j) r‖) := by
    let L₀ r := finiteVolumeBBFGridLogCoefficient (C j) (t j • LinearMap.id)
      (read j (U j + A j)) r
    have hL₀ : Summable (fun r => ‖L₀ r‖) := by
      apply firstSourceExternal_norm_summable_of_coordinates
      intro I
      let α : Fin 4 × AddChar Q[Γ] ℂ → Fin 4 := Prod.fst
      let q (a : Fin 4 × AddChar Q[Γ] ℂ) :=
        finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)
      let η (a : Fin 4 × AddChar Q[Γ] ℂ) := finiteVolumeBBFGridField Γ grid a.1 a.2
      let w (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
      let probe := finiteVolumeJetChartCoefficientCLM Γ κ ρ (s j / 2) p α q η w LinearMap.id I
      let scalar := (monomialBasis d).coord I (1 : Algebra d)
      have hcoeff (r : ℕ) : (monomialBasis d).coord I (L₀ r) =
          probe (order j r) + vacuum j r * scalar := by
        have he := finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum
          Γ p θ hθ (g j) grid site κ ρ (s j) (cΓ j) hρ (hs j) (hcΓ j) (ζ j) (t j) (ht j)
          (U j + A j)
          ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j) _).mp
            ((hbal j hj.le).add (hA j hj))) r
        change L₀ r = finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2)
          (order j r) + vacuum j r • 1 at he
        rw [he, map_add, map_smul, smul_eq_mul]
        simp only [probe, finiteVolumeJetChartCoefficientCLM_apply,
          ExteriorAlgebra.map_id, AlgHom.id_apply]
        rfl
      simp_rw [hcoeff]
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
      exact (((horder j hj).mul_left ‖probe‖).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun r => probe.le_opNorm (order j r))).add
        (by simpa only [norm_mul] using (hvac j hj).mul_right ‖scalar‖)
    let proj := (E (j + 1)).toLinearMap.toContinuousLinearMap
    have hproj (r : ℕ) : proj (L₀ r) = finiteVolumeBBFGridLogCoefficient (C j) (P j) (V j) r :=
      sampledGridLog_project (active j) (active (j + 1)) (hactive j hj)
        (eigen j) (hg j hj) (t j) (read j (U j + A j)) r
    simp_rw [← hproj]
    exact (hL₀.mul_left ‖proj‖).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => proj.le_opNorm (L₀ r))
  have hmarkSteps (j : ℕ) (hj : j < J) :
      (Summable (fun r => ‖grassmannScalarPart d (mark j r)‖) →
        grassmannScalarPart d (step j) = ∑' r, grassmannScalarPart d (mark j r)) ∧
      (Summable (fun r => ‖mark j r‖) →
        let L := ∑' r, mark j r
        E (j + 1) (R (j + 1)) = L - grassmannScalarPart d L • 1) ∧
      ∀ Q : Algebra d, E j Q = E j (R j) →
        ∀ r, mark j r = E (j + 1) (unprojectedMark j Q r) := by
    have hProjUnit : IsUnit (G j (E j (Z j * IsNilpotent.exp (actualCorrection j)))) := by
      have h := (hunit j hj).map (E (j + 1))
      rw [show E (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
          (Z j * IsNilpotent.exp (actualCorrection j))) =
          G j (E j (Z j * IsNilpotent.exp (actualCorrection j))) from
        projectedShellMoment_eq_of_subset _ _ (hactive j hj) _ (hg j hj) _ _] at h
      exact h
    have hUnitX : IsUnit (G j (X j)) := by
      rw [hX j hj] at hProjUnit
      have hlinear : G j (z j • X j) = z j • G j (X j) := by
        simp only [G, finiteVolumeShellMoment, map_smul]
      rw [hlinear, Algebra.smul_def] at hProjUnit
      have hcomm : Commute (algebraMap ℂ (Algebra d) (z j)) (G j (X j)) :=
        Algebra.commutes (z j) (G j (X j))
      exact (hcomm.isUnit_mul_iff.mp hProjUnit).2
    have hcomm := hVCommute j hj
    have hOrd (r : ℕ) : grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
        (C j) (P j) (V j) r) = vacuum j r := by
      have he := sampledGridLog_project (active j) (active (j + 1))
        (hactive j hj) (eigen j) (hg j hj) (t j) (read j (U j + A j)) r
      rw [← he]
      exact grassmannScalarPart_exteriorMap _ _
    have hO : Summable (fun r => ‖grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (C j) (P j) (V j) r)‖) := by
      simp only [hOrd]
      exact hvac j hj
    rw [hVExp j hj] at hUnitX
    have hquot : step j = Ring.inverse (G j (NormedSpace.exp (V j))) *
        G j (NormedSpace.exp (V j) * E j (R j)) := by
      change Ring.inverse (G j (X j)) * G j (E j (R j) * X j) = _
      rw [hVExp j hj, ← hcomm.exp_left.eq]
    have hmark (r : ℕ) : deriv (fun u : ℂ =>
        finiteVolumeBBFGridLogCoefficient (C j) (P j) (V j + u • E j (R j)) (r + 1)) 0 =
          mark j r :=
      (witnessEndpoint_shellGridLogOrder_hasDerivAt (C j) (P j) (V j) (E j (R j)) r).deriv
    refine ⟨?_, ?_, ?_⟩
    · intro hMark
      rw [hquot]
      have h := witnessEndpoint_shellQuotient_scalar_eq_tsum_gridLog_of_summable
        (C j) (P j) (V j) (E j (R j)) hcomm hUnitX hO
      simp only [hmark] at h
      exact h hMark
    · intro hMark L
      have hV : GrassmannEven (V j) := by
        rw [grassmannEven_iff_parityMap]
        change parityMap _ (ExteriorAlgebra.map _ (read j (U j + A j))) = _
        rw [parityMap_exteriorMap, (grassmannEven_iff_parityMap _).mp
          (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j)
            hρ (hs j) _ ((hbal j hj.le).add (hA j hj))).1]
      have hStep : step j = L := by
        rw [hquot]
        have h := witnessEndpoint_shellQuotient_eq_tsum_gridLog_of_summable
          (C j) (P j) (V j) (E j (R j)) hV hcomm hUnitX (hLog j hj)
        simp only [hmark] at h
        exact h hMark
      exact (hR j hj).2.trans (congrArg (fun Y => Y - grassmannScalarPart d Y • 1)
        ((hscale j hj).trans hStep))
    · intro Q hQ r
      have hPencil (u : ℂ) :
          E (j + 1) (finiteVolumeBBFGridLogCoefficient (C j) (f j)
            (read j (U j + A j) + u • Q) (r + 1)) =
          finiteVolumeBBFGridLogCoefficient (C j) (P j) (V j + u • E j (R j)) (r + 1) := by
        have h := sampledGridLog_project (active j) (active (j + 1))
          (hactive j hj) (eigen j) (hg j hj) (t j) (read j (U j + A j) + u • Q) (r + 1)
        change _ = finiteVolumeBBFGridLogCoefficient (C j) (P j)
          (E j (read j (U j + A j) + u • Q)) (r + 1) at h
        simpa only [map_add, map_smul, hQ] using h
      let L := (E (j + 1)).toLinearMap.toContinuousLinearMap
      have hd := (L.hasFDerivAt.comp_hasDerivAt 0
        (witnessEndpoint_shellGridLogOrder_hasDerivAt (C j) (f j) (read j (U j + A j)) Q r)).deriv
      change deriv (fun u : ℂ => E (j + 1) (finiteVolumeBBFGridLogCoefficient (C j) (f j)
        (read j (U j + A j) + u • Q) (r + 1))) 0 = E (j + 1) (unprojectedMark j Q r) at hd
      simp_rw [hPencil] at hd
      exact (hmark r).symm.trans hd
  have hFull (j : ℕ) (hj : j < J) : increment j = grassmannScalarPart d (step j) := by
    let ι := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
    let W := Z j * IsNilpotent.exp (actualCorrection j)
    change grassmannScalarPart d (witnessEndpointGaussianStep (C j) ι (ι W) (R j)) = _
    have hfull : witnessEndpointGaussianStep (C j) ι (ι W) (R j) =
        Ring.inverse (finiteVolumeShellMoment (C j) LinearMap.id (f j) W) *
          finiteVolumeShellMoment (C j) LinearMap.id (f j) (R j * W) := by
      simp only [ι, witnessEndpointGaussianStep, finiteVolumeShellMoment, ← map_mul]
    have hproject := (witnessEndpoint_activeCausalStep_of_supportedCovariance
      (active j) (active (j + 1)) (hactive j hj) (eigen j) (hg j hj) (t j) W (R j)
      (hunit j hj)).2.2
    rw [hfull]
    exact hproject.trans (congrArg (grassmannScalarPart d) (hscale j hj))
  have hMajorant (j : ℕ) (hj : j < J) (Q : Algebra d) (hQ : E j Q = E j (R j))
      (M : ℕ → ℝ) (hM : Summable M)
      (hbound : ∀ r, ‖grassmannScalarPart d (unprojectedMark j Q r)‖ ≤ M r) :
      increment j = ∑' r, grassmannScalarPart d (unprojectedMark j Q r) ∧
        ‖increment j‖ ≤ ∑' r, M r :=
    witnessEndpoint_sampledIncrement_eq_tsum_of_majorant (E (j + 1))
      (grassmannScalarPart_exteriorMap _)
      (increment j) (mark j) (unprojectedMark j Q) ((hmarkSteps j hj).2.2 Q hQ)
      (fun h => (hFull j hj).trans ((hmarkSteps j hj).1 h)) M hM hbound
  refine ⟨hunit, ?_, ?_, hmarkSteps, (fun j hj => (hZ j hj).1), ?_, hFull, hMajorant, ?_, ?_⟩
  · intro j hj
    exact (hR j hj).2.trans (congrArg (fun V => V - grassmannScalarPart d V • 1) (hscale j hj))
  · refine hsR.trans (congrArg (grassmannScalarPart d Q₀ + ·) ?_)
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (grassmannScalarPart d) (hscale j (Finset.mem_range.mp hj))
  · exact lastMode_unmarkedShellHistory_eq_of_activeSteps active eigen t actualCorrection bare
      Y bareLog (fun j => ∑' r, vacuum j r) J hactive hg hbare hsteps J le_rfl
  · intro Q M b rate hb hrate hrate_lt_one hQ hM hbound hdecay
    apply witnessEndpoint_stoppedScalar_bound_of_geometricShells C (fun _ => LinearMap.id)
      f actualCorrection bare Q₀ J b rate hb hrate hrate_lt_one hunit
    intro j hj
    change ‖increment j‖ ≤ _
    exact (hMajorant j hj (Q j) (hQ j hj) (M j) (hM j hj) (hbound j hj)).2.trans (hdecay j hj)
  · intro j hj
    refine ⟨(hbal j hj.le).add (hA j hj), hVCommute j hj, ?_, hLog j hj⟩
    exact ⟨z j, by dsimp only [z]; split <;> simp,
      (hX j hj).trans (congrArg ((z j) • ·) (hVExp j hj))⟩

end TiltedIsing.Impl.Transfer
