-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointTerminalRows
public import TiltedIsing.Impl.Transfer.LastModeMovingStoppedPolynomial
import TiltedIsing.Impl.Transfer.WitnessEndpointMovingStoppedReadout
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.Grassmann.ExpAdd

/-! # Physical coefficient of the terminal marked pencil -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Restore the selected kinetic action and read the coefficient of the actual
moving insertion in its stopped frame. The common prefactor is the scalar of
the unmarked stopped polynomial. The scalar and centered remainder keep
their terminal bounds after the kinetic factor and the Jacobian are restored
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingInsertion_lastMode_of_terminalReadout
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m : ℕ}
    (h : Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (Q : WitnessMovingRetainedAlgebra T y F z)
    (factor vacuum a : ℂ) (V R : Algebra 2) (hV : IsNilpotent V)
    (k : Fin 2 → ℂ) (q κ Cscalar Crows : ℝ)
    (ha : ‖a‖ ≤ Cscalar * q)
    (hR : witnessLastModeAlgebraMass R ≤ Crows * q * (T.scale : ℝ) ^ (-κ))
    (hdegree : ∀ I : Finset (Fin 4), (monomialBasis 2).coord I R ≠ 0 →
      I.card = 2 ∨ I.card = 4) :
    let X := witnessMovingIntegration T y F z
      (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y (fun _ => 0)))
    let stop := lastModeMovingStoppedPolynomial T y F z h e
    let K := bilinearForm 2 (Matrix.diagonal k)
    (∀ t : ℂ, stop (X * (1 + t • Q)) =
      factor • ((vacuum • (NormedSpace.exp V * (1 + t • (a • 1 + R)))) *
        IsNilpotent.exp K)) →
    let P := grassmannScalarPart 2 (stop X)
    let H := V + K
    P = factor * vacuum ∧ stop X = P • NormedSpace.exp H ∧
    ∃ Cq : ℂ, ∃ Rq : Algebra 2,
      witnessMovingUnnormalizedInsertion D β ξ T hT w y F z Q =
        P * berezin 2 (NormedSpace.exp H * (algebraMap ℂ (Algebra 2) Cq + Rq)) ∧
      ‖Cq‖ ≤ Cscalar * q ∧
      witnessLastModeAlgebraMass Rq ≤ Crows * q * (T.scale : ℝ) ^ (-κ) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I Rq ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  intro X stop K hterminal P H
  let +nondep : NormedAlgebra ℚ (Algebra 2) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hK : IsNilpotent K := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hcomm (W : Algebra 2) : Commute (NormedSpace.exp K) W :=
    (bilinearForm_commute (Matrix.diagonal k) W).exp_left
  have hmarked (t : ℂ) : stop (X * (1 + t • Q)) =
      (factor * vacuum) • (NormedSpace.exp H * (1 + t • (a • 1 + R))) := by
    rw [hterminal, ← firstBulkNormedExp_eq_nilpotentExp K hK, smul_mul_assoc, smul_smul,
      mul_assoc, (hcomm _).eq.symm, ← mul_assoc,
      ← NormedSpace.exp_add_of_commute (bilinearForm_commute (Matrix.diagonal k) V).symm]
  have hzero : stop X = (factor * vacuum) • NormedSpace.exp H := by
    simpa only [zero_smul, add_zero, mul_one] using hmarked 0
  have hexpScalar : grassmannScalarPart 2 (NormedSpace.exp H) = 1 := by
    have hnil : IsNilpotent H :=
      (bilinearForm_commute (Matrix.diagonal k) V).symm.isNilpotent_add hV hK
    let aug : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    rw [firstBulkNormedExp_eq_nilpotentExp _ hnil, grassmannScalarPart_eq_augmentation]
    change aug (IsNilpotent.exp H) = 1
    rw [IsNilpotent.map_exp hnil, isNilpotent_iff_eq_zero.mp (hnil.map aug),
      IsNilpotent.exp_zero]
  have hP : P = factor * vacuum := by
    change grassmannScalarPart 2 (stop X) = _
    rw [hzero, map_smul, hexpScalar, smul_eq_mul, mul_one]
  refine ⟨hP, by rw [hP]; exact hzero, a, R, ?_, ha, hR, hdegree⟩
  have hcoef := hmarked 1
  rw [show stop (X * (1 + (1 : ℂ) • Q)) = stop X + (1 : ℂ) • stop (X * Q) from
    lastModeMovingStoppedPolynomial_affine T y F z h e X Q 1] at hcoef
  simp only [one_smul, mul_add, mul_one, smul_add] at hcoef
  rw [← hzero] at hcoef
  have hstop : stop (X * Q) = (factor * vacuum) • (NormedSpace.exp H * (a • 1 + R)) := by
    simpa only [mul_add, smul_add] using add_left_cancel hcoef
  change witnessMovingRetainedReadout T y F z (X * Q) = _
  rw [← lastModeMovingStoppedPolynomial_berezin T y F z h e]
  change berezin 2 (stop (X * Q)) = _
  rw [hstop, map_smul, smul_eq_mul, hP, Algebra.algebraMap_eq_smul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Apply the marked row and scalar estimates to the physical coefficient.
The prefix readout is required for the same moving insertion and causal
history used in the row bounds. Its multiplier and selected kinetic factor
are shared by the marked and zero-source readouts, even at singular twists
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingInsertion_lastMode_of_stoppedRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (b : ℕ) (B H lo hi L κ : ℝ) (hB : 0 ≤ B) (hlo : 0 < lo)
    (hhi : 0 ≤ hi) (hL : 0 ≤ L) (hκ : 0 ≤ κ) :
    ∃ η Drows : ℝ, 0 < η ∧ 0 ≤ Drows ∧
      ∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
        (w₀ : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m₀ : ℕ}
        (h : Fintype.card (FirstStepConvolutionSlow
          (witnessMovingModeCutoff T y (sourceFastSetup F z))) = m₀ + 2)
        (frame : GeneratorSpace (m₀ + 2) ≃ₗ[ℂ] GeneratorSpace (m₀ + 2))
        (Q : WitnessMovingRetainedAlgebra T y F z),
      ∀ (s q C₀ C₁ : ℝ), rgTorusShapeNorm T ≤ H →
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi → 0 ≤ q → 0 ≤ C₁ →
      ∀ {d m : ℕ}, m ≤ b → ∀ (e : Fin (m + 2) ↪ Fin d)
        (v : Fin d → ℂ) (active : Finset (Fin d))
        (c : ℂ) (g : Fin m → ℂ) (Y : Algebra d),
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, i ∉ active → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        (∀ i : Fin 2, e (Fin.natAdd m i) ∈ active) →
        IsNilpotent Y →
      ∀ (bareCov : Matrix (Fin d) (Fin d) ℂ)
        (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
        (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
        (A : ℕ → Algebra d) (X Qgrid : Algebra d) (J : ℕ) (vacuum : ℂ),
      GrassmannEven X → GrassmannEven Qgrid →
      let bare := finiteVolumeShellMoment bareCov LinearMap.id LinearMap.id
      let Z₀ := bare X
      let Q₀ := Ring.inverse Z₀ * bare (X * Qgrid)
      let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
      let unmarked := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J
      let marked t := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A
        (bare (X * (1 + t • Qgrid))) J
      let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀
      let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
      let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
        (lastModeGridRestriction e))
      let increment j := grassmannScalarPart d (witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j)))
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
          (Z j * IsNilpotent.exp (A j))) (R j))
      IsUnit Z₀ →
      (∀ j ≤ J, GrassmannEven (Z j)) →
      (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
        IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j)))) →
      E unmarked = Complex.exp vacuum • E (IsNilpotent.exp Y) →
      ‖read Y‖ < η → ‖grassmannScalarPart d Q₀‖ ≤ C₀ * q →
      (∀ j < J, ‖increment j‖ ≤ C₁ * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) →
      ∀ (I : Fin (m + 2) → Type) [∀ k, Fintype (I k)]
        (K : ∀ k, I k → ℂ) (w : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace (m + 2)),
      read (E (R J)) = ∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (w k i) →
      (∀ k i j, (∑ a, ‖w k i j a‖) ≤ L *
        Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) →
      (∀ k, (∑ i, ‖K k i‖) ≤ q * s ^ (κ - ((k.val : ℝ) + 1))) →
      ∀ (factor vacuumScalar : ℂ) (V : Algebra 2), IsNilpotent V →
      ∀ (k : Fin 2 → ℂ),
      let kinetic := bilinearForm 2 (Matrix.diagonal k)
      let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
        (c • lastModeGridRestriction (e ∘ Fin.natAdd m))
      let X₀ := witnessMovingIntegration T y F z
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w₀ y (fun _ => 0)))
      let stop := lastModeMovingStoppedPolynomial T y F z h frame
      (∀ t : ℂ, stop (X₀ * (1 + t • Q)) =
        factor • (terminal (marked t) * IsNilpotent.exp kinetic)) →
      terminal (IsNilpotent.exp Y) = vacuumScalar • NormedSpace.exp V →
      let P := grassmannScalarPart 2 (stop X₀)
      let H := V + kinetic
      P = (factor * Complex.exp vacuum) * vacuumScalar ∧
      stop X₀ = P • NormedSpace.exp H ∧
      ∃ a : ℂ, ∃ W : Algebra 2,
        witnessMovingUnnormalizedInsertion D β ξ T hT w₀ y F z Q =
          P * berezin 2 (NormedSpace.exp H * (algebraMap ℂ (Algebra 2) a + W)) ∧
        ‖a‖ ≤ (C₀ + C₁ * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ + Drows) * q ∧
        witnessLastModeAlgebraMass W ≤ Drows * q * (T.scale : ℝ) ^ (-κ) ∧
        ∀ U : Finset (Fin 4), (monomialBasis 2).coord U W ≠ 0 → U.card = 2 ∨ U.card = 4 := by
  obtain ⟨η, Drows, hη, hDrows, hrows⟩ :=
    witnessEndpoint_markedTerminal_of_stoppedRows b B H lo hi L κ hB hlo hhi hL hκ
  refine ⟨η, Drows, hη, hDrows, ?_⟩
  intro β ξ T hT w₀ y F z m₀ h frame Q s q C₀ C₁ hT' hlo' hhi' hq hC₁ d m hm e v active c g Y hv hva hg hgscale
    hsel hY bareCov C f A X Qgrid J vacuum hX hQ bare Z₀ Q₀ Z unmarked marked R E read increment
    hbare hZ hA hchart hsmall hinitial hincrement I _ K w hrepr hfield hmass factor vacuumScalar V hV
    k kinetic terminal X₀ stop hprefix hterminal P H₀
  obtain ⟨a, W, hmarked, ha, hW, hdegree⟩ :=
    hrows T s q C₀ C₁ hT' hlo' hhi' hq hC₁ hm e v active c g Y hv hva hg hgscale hsel hY
      bareCov C f A X Qgrid J vacuum hX hQ hbare hZ hA hchart hsmall hinitial hincrement
      I K w hrepr hfield hmass
  apply witnessMovingInsertion_lastMode_of_terminalReadout D β ξ hT w₀ y F z h frame Q
    (factor * Complex.exp vacuum) vacuumScalar a V W hV k q κ _ Drows ha hW hdegree
  intro t
  change stop (X₀ * (1 + t • Q)) =
    (factor * Complex.exp vacuum) •
      ((vacuumScalar • (NormedSpace.exp V * (1 + t • (a • 1 + W)))) *
        IsNilpotent.exp kinetic)
  have hmarked' : terminal (marked t) =
      Complex.exp vacuum • (terminal (IsNilpotent.exp Y) * (1 + t • (a • 1 + W))) :=
    hmarked t
  rw [hprefix t, hmarked', hterminal, smul_mul_assoc, smul_smul]
  simp only [smul_mul_assoc]

end TiltedIsing.Impl.Transfer
