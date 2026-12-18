-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedScalar
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTerminalNorm
public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedSeed
import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedHistoryParity
import TiltedIsing.Impl.Transfer.WitnessLastModeMarkedHistory
import all TiltedIsing.Impl.Transfer.WitnessEndpointMovingTerminalActive
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import all TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # The stopped response of the sampled matched prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At the common sampled stop,
the unmarked chart guards suffice for the scalar and degree-two/four
estimate of every balanced anchored insertion. The finite prefix uses
the given finite corrections and the signed dual of the
physical insertion on the outer grid. The stopped response integrates
the retained discarded modes and the same two selected modes. Its
constant is chosen before the member, torus, twist, anchor and insertion.
The unmarked retained chart identity supplies the vacuum factor for
the entire marked pencil. -/
theorem witnessEndpoint_sampledStop_of_supportedShells
    (H cstar : ℝ) (C₀ : JetFlowConstants)
    (bModes : ℕ) (B hi L sMin sMax : ℝ) (hB : 0 ≤ B) (hstar : 0 < cstar)
    (hhi : 0 ≤ hi) (hL : 1 ≤ L) (hsMin : 0 < sMin) (hsMax : 0 < sMax) :
    ∃ η Cterminal : ℝ, 0 < η ∧ 0 < Cterminal ∧
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (Zref : ℕ → ℝ), (∀ j, 0 < Zref j) →
      (∀ j w q, adaptedInfraredCutoff D j q = 0 → g j w q = 0) →
    LastModeSampledF54ShellBudget D g
      (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ)) H cstar C₀ →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (y : Fin 3 → ℂ) (J : ℕ),
    cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let t (j : ℕ) : ℂ := Real.sqrt (Zref j / Zref (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    let s₀ := D.shell.dStar.1
    let Λ := C₀.c₁ / C₀.cΓ
    ∀ {n d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (_site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d)
    (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (_hY : SpatialKernelColourBalanced out Y) (_hd : n ≤ d)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (u : ℕ → FiniteVolumeJetChart Γ)
    (a c q : ℝ),
    2 * κ * Real.sqrt s₀ ≤ a → 2 * (ρ * Real.sqrt s₀) ≤ c →
    singleInsertionNorm out a c x Y ≤ q →
    (∀ j < J, Λ * ‖u j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, WitnessGridChartBalanced (u j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let Q₀ := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
      (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out grid p)) Y
    let _anchor := torusFirstStepModeQuotientEquiv T x.1
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    ∀ correction : ℕ → Algebra d,
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    let X j := Z j * IsNilpotent.exp (correction j)
    let U j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (u j)
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (X j))) →
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (X j) = μ • NormedSpace.exp (E j (U j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1))) (E j (U j)) r‖)) →
    (∀ j ≤ J, GrassmannEven (Z j)) →
    (∀ j < J, IsNilpotent (correction j) ∧ GrassmannEven (correction j)) →
    ∀ {m : ℕ}, m ≤ bModes →
    ∀ (e : Fin (m + 2) ↪ Fin d) (v : Fin d → ℂ) (gTerminal : Fin m → ℂ) (Yterm : Algebra d),
    let r : ℂ := Real.sqrt (T.scale : ℝ)
    (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
    (∀ i, i ∉ active J → v i = 0) →
    (∀ i, ‖gTerminal i‖ ≤ B) →
    (∀ i, r ^ 2 * gTerminal i = v (e (Fin.castAdd 2 i))) →
    (∀ i, e i ∈ active J) →
    (∀ l i, |jetMomentumCoordinate (momentum (e l)) i| ≤ L * s J) →
    IsNilpotent Yterm → GrassmannEven Yterm →
    let read := ExteriorAlgebra.map ((diracScalarGeneratorMap r id id).comp
      (lastModeGridRestriction e))
    ‖read Yterm‖ < η →
    let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
      (r • lastModeGridRestriction (e ∘ Fin.natAdd m))
    let U := terminal (IsNilpotent.exp Yterm)
    let P := Ring.inverse U * terminal (E J (IsNilpotent.exp Yterm) * E J (R J))
    let aStop := grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J) +
      grassmannScalarPart 2 P
    let remainder := P - grassmannScalarPart 2 P • 1
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction
    ∀ vacuum : ℂ, E J (history Z₀ J) = Complex.exp vacuum • E J (IsNilpotent.exp Yterm) →
    (∀ mark : ℂ, terminal (history (Z₀ * (1 + mark • Q₀)) J) =
      Complex.exp vacuum • (U * (1 + mark • (aStop • 1 + remainder)))) ∧
      ‖aStop‖ ≤ Cterminal * q ∧
      witnessLastModeAlgebraMass remainder ≤ Cterminal * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I remainder ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨η, Cterminal, hη, hC, hterm⟩ := witnessEndpoint_stoppedResponse_of_sampledMass
    bModes B H cstar hi L sMin sMax (29 / 5) hB hstar hhi hL hsMin hsMax (by norm_num)
  refine ⟨η, Cterminal, hη, hC, ?_⟩
  intro D g Zref hZref hSupport hbudget T hT y J hstop htop hs₀min hs₀max Γ p t κ ρ s₀ Λ n d b grid site
    Z₀ cut out Y hY hd x u a c q ha hc hQ hsmall hu s θ Q₀ anchor τ momentum active C E f
    correction R Z X U hunit hchart hlog hZeven hAeven m hm e v gTerminal Yterm r hv hvactive hg
    hgscale hactive hjet hYnil hYeven read hYsmall terminal Uterm P aStop remainder history vacuum hVacuum
  let flip (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      QuotientHexVertex (rgPeriodLattice T.basis) := (-v.1, !v.2)
  obtain ⟨Y', hY', hnorm, hreadout⟩ := witnessEndpoint_sampledSignedSeed_norm_eq y cut out grid p x Y hY a c
  have hnorm' : singleInsertionNorm (flip ∘ out) a c (flip x) Y' ≤ q := hnorm.le.trans hQ
  have hseed : ExteriorAlgebra.map (lastModeSpatialGridMap y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) (flip ∘ out) grid p) Y' = Q₀ :=
    hreadout.symm
  have hanchor : -torusFirstStepModeQuotientEquiv T (flip x).1 = anchor := by
    change -torusFirstStepModeQuotientEquiv T (-x.1) = torusFirstStepModeQuotientEquiv T x.1
    rw [map_neg, neg_neg]
  obtain ⟨hrows, _, hscalar⟩ := witnessEndpoint_sampledScalarDecay_of_supportedShells
    D g Zref hZref hSupport H cstar C₀ hbudget T hT y J hstop grid site Z₀ cut (flip ∘ out) Y'
    hY' hd (flip x) u a c q ha hc hnorm' hsmall hu correction hunit hchart hlog
  dsimp only at hrows hscalar
  rw [hseed, hanchor] at hrows
  rw [hseed] at hscalar
  obtain ⟨coeff, hbal, hrow, hmass⟩ := hrows J le_rfl
  have hQeven : GrassmannEven Q₀ := by
    rw [grassmannEven_iff_parityMap, show Q₀ = ExteriorAlgebra.map _ Y from rfl,
      endpoint_parityMap_substitution, (grassmannEven_iff_parityMap Y).mp
        (witnessEndpoint_even_of_colourBalanced out Y hY)]
  have hReven : GrassmannEven (E J (R J)) := by
    have h := witnessEndpoint_scalarFreeHistory_even_of_units C (fun _ => LinearMap.id) f
      correction Z₀ Q₀ hQeven J (fun j hj => hZeven j hj.le)
      (fun j hj => ⟨(hAeven j hj).1, (hAeven j hj).2, hunit j hj⟩) J le_rfl
    rw [grassmannEven_iff_parityMap, show E J = ExteriorAlgebra.map
      (finiteVolumeActiveModeProjection (active J)) from rfl,
      endpoint_parityMap_substitution, (grassmannEven_iff_parityMap _).mp h]
  let field (l : JetLeg × Q[Γ]) := ExteriorAlgebra.ι ℂ
    (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2)
  let F := firstStepGaussianLinearGeneratorMap
    (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
    (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
  let slot (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
  let basis (l : JetLeg × Q[Γ]) :=
    if decide (l.1.1.val % 2 = 0) then blackVector (slot l) else whiteVector (slot l)
  have hfield : (fun l => ExteriorAlgebra.ι ℂ (F (basis l))) = field := by
    funext l
    simpa only [F, slot, basis, field, decide_eq_true_eq] using congrArg (ExteriorAlgebra.ι ℂ)
      (finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site l)
  let node (i : FiniteVolumeBBFSiteWordIndex Γ d) := ((finiteVolumeBBFSiteWord i).map field).prod
  have hrow' : E J (∑ i, coeff i • node i) = E J (R J) := by
    change E J (∑ i, coeff i • ((finiteVolumeBBFSiteWord i).map
      (fun l => ExteriorAlgebra.ι ℂ (F (basis l)))).prod) = E J (R J) at hrow
    simpa only [hfield, node] using hrow
  let restrict := ExteriorAlgebra.map (lastModeGridRestriction e)
  have hrestrict : restrict (E J (R J)) = restrict (∑ i, coeff i • node i) := by
    rw [← hrow']
    change (ExteriorAlgebra.map (lastModeGridRestriction e)).comp
      (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active J))) _ = _
    rw [ExteriorAlgebra.map_comp_map, gridRestriction_comp_active e (active J) hactive]
  have hq : 0 ≤ q := by
    have hρ : 0 ≤ ρ := zero_le_one.trans C₀.rho_ge_one
    have hc₀ : 0 ≤ c := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg hρ (Real.sqrt_nonneg s₀))).trans hc
    refine (show 0 ≤ singleInsertionNorm out a c x Y from ?_).trans hQ
    unfold singleInsertionNorm
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨hUterm, haStop, hrem, hdegrees⟩ := hterm T hT hm grid e τ κ ρ s₀ q
    (half_pos C₀.κ_pos).le C₀.rho_ge_one hs₀min hs₀max
    hq J hstop htop C f correction Z₀ Q₀ Yterm v (active J) gTerminal hv hvactive hg hgscale
    (fun i => hactive (Fin.natAdd m i)) hYnil hYeven hYsmall hReven hscalar hjet anchor coeff
    hbal hmass hrestrict
  refine ⟨?_, haStop, hrem, hdegrees⟩
  intro mark
  let Q := witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀
  let scalar := grassmannScalarPart d (Q J)
  let ψ := r • lastModeGridRestriction (e ∘ Fin.natAdd m)
  have hψ : ψ.comp (finiteVolumeActiveModeProjection (active J)) = ψ := by
    dsimp only [ψ]
    rw [LinearMap.smul_comp]
    exact congrArg (r • ·) (gridRestriction_comp_active (e ∘ Fin.natAdd m) (active J)
      (fun i => hactive (Fin.natAdd m i)))
  have hproject (W : Algebra d) : terminal W = terminal (E J W) :=
    witnessEndpoint_terminalMoment_project (active J) v ψ hvactive hψ W
  have hmark : history (Z₀ * (1 + mark • Q₀)) J =
      history Z₀ J + mark • (Q J * history Z₀ J) := by
    have hcomm (j : ℕ) (hj : j ≤ J) : Commute (Z j) (Q j) := (hZeven j hj).commute _
    have hcomm₀ : Commute Z₀ Q₀ := hcomm 0 (Nat.zero_le J)
    rw [mul_add, mul_one, mul_smul_comm, hcomm₀.eq]
    exact witnessMarkedShellHistory_eq_of_endpoint C (fun _ => LinearMap.id) f correction
      Z₀ Q₀ Q rfl J mark hunit (fun _ _ => rfl) hcomm
  have hsplit : E J (Q J) = E J (R J) + scalar • 1 := by
    obtain ⟨hfull, hzero⟩ := witnessEndpoint_actualHistory_eq_scalarShells_of_units
      C (fun _ => LinearMap.id) f correction Z₀ Q₀ J hunit
    obtain ⟨z, hz⟩ : ∃ z : ℂ, Q J = R J + z • 1 := ⟨_, hfull⟩
    change grassmannScalarPart d (R J) = 0 at hzero
    have hsc (z : ℂ) : grassmannScalarPart d (z • (1 : Algebra d)) = z := by
      rw [grassmannScalarPart_eq_augmentation]
      simp
    have hscalar : scalar = z := by
      dsimp only [scalar]
      rw [hz, map_add, hzero, zero_add, hsc]
    rw [hz, map_add, map_smul, map_one, hscalar]
  have hExpEven : GrassmannEven (E J (IsNilpotent.exp Yterm)) := by
    rw [grassmannEven_iff_parityMap, show E J = ExteriorAlgebra.map
      (finiteVolumeActiveModeProjection (active J)) from rfl, endpoint_parityMap_substitution,
      IsNilpotent.map_exp hYnil, (grassmannEven_iff_parityMap Yterm).mp hYeven]
  have hDenom : Uterm * P = terminal (E J (IsNilpotent.exp Yterm) * E J (R J)) :=
    Ring.mul_inverse_cancel_left _ _ hUterm
  have hA : aStop • (1 : Algebra 2) + remainder = P + scalar • 1 := by
    dsimp only [aStop, remainder, scalar, Q]
    rw [add_smul]
    abel
  have hUread : terminal (E J (IsNilpotent.exp Yterm)) = Uterm := (hproject _).symm
  rw [hmark, hproject (_ + _), map_add, map_smul, map_mul, hVacuum, hsplit, hA]
  simp only [add_mul, mul_smul_comm, smul_mul_assoc, one_mul]
  rw [(hExpEven.commute (E J (R J))).eq.symm]
  simp only [terminal, finiteVolumeShellMoment, map_add, map_smul]
  change Complex.exp vacuum • terminal (E J (IsNilpotent.exp Yterm)) +
      mark • (Complex.exp vacuum • (terminal (E J (IsNilpotent.exp Yterm) * E J (R J)) +
        scalar • terminal (E J (IsNilpotent.exp Yterm)))) = _
  rw [hUread, ← hDenom, mul_add, mul_one, mul_smul_comm, mul_add, mul_smul_comm, mul_one]
  rw [smul_comm mark (Complex.exp vacuum), ← smul_add]

set_option backward.isDefEq.respectTransparency false in
/-- Use the stopped insertion estimate with the matched member's sampled
shells and finite correction. -/
theorem witnessEndpoint_sampledMatchedStop_of_activePrefix
    (H cstar : ℝ) (C₀ : JetFlowConstants)
    (bModes : ℕ) (B hi L sMin sMax : ℝ) (hB : 0 ≤ B) (hstar : 0 < cstar)
    (hhi : 0 ≤ hi) (hL : 1 ≤ L) (hsMin : 0 < sMin) (hsMax : 0 < sMax) :
    ∃ η Cterminal : ℝ, 0 < η ∧ 0 < Cterminal ∧
    ∀ {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀), O.FlowIsCausal →
    LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H cstar C₀ →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (y : Fin 3 → ℂ) (J : ℕ),
    cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
    (T.scale : ℝ) * infraredScale D.shell J ≤ hi →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let Zmatched := O.referenceNormalization
    let g := O.normalizedShells
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    let s₀ := D.shell.dStar.1
    let Λ := C₀.c₁ / C₀.cΓ
    ∀ {n d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d)
    (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (u : ℕ → FiniteVolumeJetChart Γ)
    (a c q : ℝ),
    2 * κ * Real.sqrt s₀ ≤ a → 2 * (ρ * Real.sqrt s₀) ≤ c →
    singleInsertionNorm out a c x Y ≤ q →
    (∀ j < J, Λ * ‖u j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, WitnessGridChartBalanced (u j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let Q₀ := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
      (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out grid p)) Y
    let _anchor := torusFirstStepModeQuotientEquiv T x.1
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    let hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
      have h (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
        rw [norm_mul, show ‖θ x‖ = 1 by simp [θ, torusFirstStepOrientationCharacter_norm], mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, finiteVolumeBBFGridRowPhase]
      split_ifs <;> simp [h]
    let correction j :=
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
        ((O.gridCorrection j).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
          (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j)
          (half_pos C₀.κ_pos).le (zero_lt_one.trans_le C₀.rho_ge_one)
          (div_pos D.shell.dStar.property (by positivity)) (O.gridCorrection_finiteAt j κ ρ))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    let X j := Z j * IsNilpotent.exp (correction j)
    let U j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (u j)
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (X j))) →
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (X j) = μ • NormedSpace.exp (E j (U j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1))) (E j (U j)) r‖)) →
    (∀ j ≤ J, GrassmannEven (Z j)) →
    (∀ j < J, IsNilpotent (correction j) ∧ GrassmannEven (correction j)) →
    ∀ {m : ℕ}, m ≤ bModes →
    ∀ (e : Fin (m + 2) ↪ Fin d) (v : Fin d → ℂ) (gTerminal : Fin m → ℂ) (Yterm : Algebra d),
    let r : ℂ := Real.sqrt (T.scale : ℝ)
    (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
    (∀ i, i ∉ active J → v i = 0) →
    (∀ i, ‖gTerminal i‖ ≤ B) →
    (∀ i, r ^ 2 * gTerminal i = v (e (Fin.castAdd 2 i))) →
    (∀ i, e i ∈ active J) →
    (∀ l i, |jetMomentumCoordinate (momentum (e l)) i| ≤ L * s J) →
    IsNilpotent Yterm → GrassmannEven Yterm →
    let read := ExteriorAlgebra.map ((diracScalarGeneratorMap r id id).comp
      (lastModeGridRestriction e))
    ‖read Yterm‖ < η →
    let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
      (r • lastModeGridRestriction (e ∘ Fin.natAdd m))
    let U := terminal (IsNilpotent.exp Yterm)
    let P := Ring.inverse U * terminal (E J (IsNilpotent.exp Yterm) * E J (R J))
    let aStop := grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J) +
      grassmannScalarPart 2 P
    let remainder := P - grassmannScalarPart 2 P • 1
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction
    ∀ vacuum : ℂ, E J (history Z₀ J) = Complex.exp vacuum • E J (IsNilpotent.exp Yterm) →
    (∀ mark : ℂ, terminal (history (Z₀ * (1 + mark • Q₀)) J) =
      Complex.exp vacuum • (U * (1 + mark • (aStop • 1 + remainder)))) ∧
      ‖aStop‖ ≤ Cterminal * q ∧
      witnessLastModeAlgebraMass remainder ≤ Cterminal * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I remainder ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨η, Cterminal, hη, hC, stop⟩ := witnessEndpoint_sampledStop_of_supportedShells
    H cstar C₀ bModes B hi L sMin sMax hB hstar hhi hL hsMin hsMax
  refine ⟨η, Cterminal, hη, hC, ?_⟩
  intro D κ₀ ρ₀ O hO hbudget T hT y J hstop htop hs₀min hs₀max Γ p Zmatched g t κ ρ s₀ Λ n d b
    grid site Z₀ cut out Y hY hd x u a c q ha hc hQ hsmall hu s θ Q₀ anchor τ momentum active C E f
    phase hphase correction
  exact stop D O.normalizedShells O.referenceNormalization O.referenceNormalization_pos
    (fun j w q hq => by
      rw [O.normalizedShells_eq_gridMultiplier_of_causal hO j]
      exact jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero D j _ _ _ _ false _ hq)
    hbudget T hT y J hstop htop hs₀min hs₀max grid site Z₀ cut out Y hY hd x u a c q
    ha hc hQ hsmall hu correction

end TiltedIsing.Impl.Transfer
