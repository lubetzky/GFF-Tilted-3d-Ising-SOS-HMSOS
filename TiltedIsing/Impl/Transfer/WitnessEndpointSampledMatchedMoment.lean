-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuumStop
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledGridStop
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledStopGeometry
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.Transfer.WitnessLastModeEndpointDegrees
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
import Mathlib.Tactic

/-! # The bounded arbitrary-insertion moment on the common sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.47 [`lem:one-insertion-rg`]. At the selected modes of the
common sampled vacuum prefix, the actual signed grid pencil of every
balanced insertion has scalar bound `Cmark * q` and remainder bound
`Cmark * q * N ^ (-1/2)`. The unmarked terminal polynomial is the
same moment of the same vacuum chart. The threshold for that unmarked
chart and both marked constants precede the member, torus, character,
anchor and insertion. -/
theorem witnessEndpoint_sampledMarkedMoment_of_matchedVacuum
    (H lo hi I cDen sMin sMax : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 0 ≤ I) (hcDen : 0 < cDen) (hsMin : 0 < sMin) (hsMax : 0 < sMax)
    (P : JetFlowConstants) :
    ∃ η Cmark : ℝ, 0 < η ∧ 0 < Cmark ∧
    ∀ {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
      (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀), O.FlowIsCausal →
    O.initialInteraction.PhysicalReal →
    LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H lo P →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let s := infraredScale D.shell
    let Z := O.referenceNormalization
    let t j := Real.sqrt (Z j / Z (j + 1))
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    lo ≤ (T.scale : ℝ) * s J → (T.scale : ℝ) * s J ≤ hi →
    (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) →
    (∀ ν, adaptedInfraredCutoff D J (S.q ν) = 1) →
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      cDen * Z S.J * momentumNorm q ≤ ‖(Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    let Γ := torusFirstStepModePeriodLattice T
    ∀ (ω : Fin S.discarded → Fin 2) {d b n : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
      (X : Algebra d) (hX : GrassmannEven X)
      (u : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ)
      (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
      (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)) (α γ q : ℝ),
    P.κ * Real.sqrt D.shell.dStar.val ≤ α → 2 * (P.ρ * Real.sqrt D.shell.dStar.val) ≤ γ →
    singleInsertionNorm out α γ x Y ≤ q →
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) → ‖u J‖ < η →
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let momentum i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := coefficientRgRetainedCutoffModes D j momentum
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let κ := P.κ / 2
    let ρ := P.ρ
    let hs j : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hρ : 0 < ρ := zero_lt_one.trans_le P.rho_ge_one
    let hτ (w : Fin 2) (l : ℤ × ℤ) : ‖τ w l‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) l * θ l‖ = 1
      rw [norm_mul, show ‖θ l‖ = 1 by simp [θ, torusFirstStepOrientationCharacter_norm], mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    let ζ j := (Z (j + 1) : ℂ) / (Z j : ℂ)
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1))
        (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1))
          ((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let g := O.normalizedShells
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let L i := linearDispersion D.shell (grid i).1 (momentum i)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    (∀ j < J, (P.c₁ / P.cΓ) * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      P.cΓ hρ (hs j) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    (∀ j ≤ J, E j (history (dual X) j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    let mask := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded
    let scale := Real.sqrt (T.scale : ℝ)
    let a := (t S.J : ℂ)⁻¹
    let v i := if i ∈ mask then
      (Z S.J : ℂ) * ((adaptedInfraredCutoff D J (momentum i) : ℂ) /
        ((Z S.J : ℂ) * L i + (localDispersion D.shell (grid i).1 (momentum i) - L i)))
      else 0
    let ψ := (scale : ℂ) • lastModeGridRestriction select
    let markGrid := ExteriorAlgebra.map (lastModeSpatialGridMap y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) out grid D.shell.p) Y
    let W := finiteVolumeShellMoment (Matrix.diagonal (fun i => a ^ 2 * v i)) LinearMap.id ψ
      (IsNilpotent.exp (readChart J (u J)))
    let U := ExteriorAlgebra.map (a • (-firstBulkDualGeneratorMap 2)) W
    ∃ (z : ℂ) (rem : Algebra 2),
      (∀ mark : ℂ, lastModeCausalGridMoment D Γ θ grid Z (fun j => R.z (j + 1)) t S.J
        mask select scale (X * (1 + mark • markGrid)) =
        Complex.exp (vacuum J) • (U * (1 + mark • (z • 1 + rem)))) ∧
      ‖z‖ ≤ Cmark * q ∧
      witnessLastModeAlgebraMass rem ≤ Cmark * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I rem ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨bModes, Lcap, B, K, hLcap, hB, hK, geometry⟩ :=
    LastModeMovingCoordinates.sampledWitnessStopGeometry_of_commonBounds H lo hi I cDen hH hlo hhi hI hcDen P
  obtain ⟨η, Cstop, hη, hCstop, stop⟩ :=
    witnessEndpoint_sampledMatchedStop_of_vacuumPrefix H lo P bModes B hi Lcap sMin sMax
      hB hlo hhi hLcap hsMin hsMax
  obtain ⟨G, hG, gridReadout⟩ := witnessEndpoint_sampledGridMoment_of_vacuumPencil
  let Cmark := max 1 G * Cstop
  refine ⟨η / (K + 1), Cmark, div_pos hη (by positivity), by
      dsimp only [Cmark]
      exact mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hCstop, ?_⟩
  intro D κ₀ ρ₀ O hO hV hbudget hI' hlo' hhi' T y S hshape J s Z t R hloStop hhiStop
    hq hplateau hnear hden Γ ω d b n grid site X hX u vacuum cut out Y hY hd x α γ q hα hγ hnorm
    hu huSmall θ τ momentum active E κ ρ hs hρ hτ ζ A readChart g C f L kinetic dual history hsmall
    horder hvac hprefix mask select scale a v ψ markGrid W U
  have hr : |Z (S.J + 1) / Z S.J - 1| ≤ P.ε₀ := by
    have h := (hbudget.2.1 S.J).1
    change ‖(Z (S.J + 1) : ℂ) / (Z S.J : ℂ) - 1‖ ≤ P.ε₀ at h
    simpa only [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using h
  have ha : ‖a‖ ≤ 2 := by
    change ‖(↑√(Z S.J / Z (S.J + 1)) : ℂ)⁻¹‖ ≤ 2
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_inv, inv_div]
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2
    have hε : P.ε₀ ≤ 1 / 96 := P.epsilon_le.trans (min_le_left _ _)
    linarith [(abs_le.mp hr).2]
  let gd i :=
    let k := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let L := linearDispersion D.shell (ω i) k
    (Z S.J : ℂ) * ((adaptedInfraredCutoff D J k : ℂ) /
      ((Z S.J : ℂ) * L + (localDispersion D.shell (ω i) k - L)))
  let discard := Finset.univ.filter (fun i => gd i ≠ 0)
  let e : Fin discard.card ↪ Fin S.discarded :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe discard)).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩
  let embed := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
  let gTerminal (i : Fin discard.card) := a ^ 2 * (gd (e i) / (T.scale : ℂ))
  obtain ⟨hb, hsupp, hactive, hg, hgscale, hmem, hselect, hmom, hread⟩ :=
    geometry D hI' (Z S.J) (O.referenceNormalization_pos S.J) a ha
      S hshape hloStop hhiStop hq hplateau hnear hden ω grid
  have hreadSmall : ‖ExteriorAlgebra.map
      ((diracScalarGeneratorMap (scale : ℂ) id id).comp (lastModeGridRestriction embed))
      (readChart J (u J))‖ < η := by
    have hscale : K * ‖u J‖ ≤ (K + 1) * ‖u J‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    have hlt := (lt_div_iff₀ (show 0 < K + 1 by positivity)).mp huSmall
    rw [mul_comm] at hlt
    exact (hread (u J) (hu J le_rfl)).trans_lt (hscale.trans_lt hlt)
  have hθ (l : ℤ × ℤ) : ‖θ l‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  have hA (j : ℕ) : WitnessGridChartBalanced (A j) ∧ E j (kinetic j) = E j (readChart j (A j)) := by
    cases j with
    | zero =>
      refine ⟨by simp [A, WitnessGridChartBalanced], ?_⟩
      change E 0 0 = E 0 (readChart 0 0)
      have hzero := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s 0) 0 0
      rw [zero_add, left_eq_add] at hzero
      exact congrArg (E 0) hzero.symm
    | succ j =>
      let z := (R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))
      let chart := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1)) z
      obtain ⟨hbal, _, he⟩ :=
        lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) z
      refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s (j + 1)) hρ
        (hs (j + 1)) chart hbal, ?_⟩
      have he' := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
        (s (j + 1)) hρ (hs (j + 1)) chart
        ((witnessGridChartBalanced_iff_decode Γ κ ρ (s (j + 1)) hρ (hs (j + 1)) chart).mp hbal) hτ
      change E (j + 1) (kinetic (j + 1)) =
        E (j + 1) (readChart (j + 1) (witnessGridChartAlternating Γ τ hτ κ ρ
          (s (j + 1)) hρ (hs (j + 1)) chart))
      rw [show readChart (j + 1) _ = readChart (j + 1) chart from he']
      exact he.symm
  have hEven : GrassmannEven (dual X) := by
    rw [grassmannEven_iff_parityMap]
    change parityMap _ (ExteriorAlgebra.map _ X) = _
    rw [parityMap_exteriorMap, (grassmannEven_iff_parityMap _).mp hX]
  have hα' : 2 * κ * Real.sqrt D.shell.dStar.val ≤ α := by
    change 2 * (P.κ / 2) * Real.sqrt D.shell.dStar.val ≤ α
    rw [show 2 * (P.κ / 2) = P.κ by ring]
    exact hα
  obtain ⟨z, rem, hStop, hz, hrem, hdegree⟩ :=
    stop O hO hV hbudget T hshape y J hloStop hhiStop hlo' hhi' grid site (dual X)
      cut out Y hY hd x u A vacuum α γ q hα' hγ hnorm hsmall hu (fun j _ => (hA j).1)
      hEven hprefix (fun j _ => (hA j).2) horder hvac
      hb embed (fun i => a ^ 2 * v i) gTerminal hsupp hactive hg hgscale hmem hmom hreadSmall
  let Xmark (mark : ℂ) := X * (1 + mark • markGrid)
  let seed (mark : ℂ) := dual (Xmark mark)
  have hseed (mark : ℂ) : seed mark =
      dual X * (1 + mark • ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
        (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) out grid D.shell.p)) Y) := by
    simp only [seed, Xmark, map_mul, map_add, map_one, map_smul, markGrid, dual,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hselect' : (embed : Fin (discard.card + 2) → Fin d) ∘ Fin.natAdd discard.card = select := hselect
  have hPencil (mark : ℂ) :
      finiteVolumeShellMoment (Matrix.diagonal (fun i => a ^ 2 * v i)) LinearMap.id ψ
        (history (seed mark) J) = Complex.exp (vacuum J) • (W * (1 + mark • (z • 1 + rem))) := by
    rw [hseed]
    dsimp only [ψ, W]
    rw [← hselect']
    exact hStop mark
  obtain ⟨hGrid, hMass⟩ := gridReadout O hO H lo P hbudget Γ θ grid S.J mask select scale
    Xmark (Complex.exp (vacuum J)) z W rem hPencil
  let read := ExteriorAlgebra.map (a • (-firstBulkDualGeneratorMap 2))
  have hq₀ : 0 ≤ q := by
    have hγ₀ : 0 ≤ γ := (show 0 ≤ 2 * (P.ρ * Real.sqrt D.shell.dStar.val) by positivity).trans hγ
    exact (show 0 ≤ singleInsertionNorm out α γ x Y by unfold singleInsertionNorm; positivity).trans hnorm
  refine ⟨z, read rem, hGrid, hz.trans ?_, hMass.trans ?_, ?_⟩
  · dsimp only [Cmark]
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hCstop.le hq₀) (le_max_left _ _)
  · dsimp only [Cmark]
    rw [show max 1 G * Cstop * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) =
      max 1 G * (Cstop * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ))) by ring]
    exact mul_le_mul (le_max_right _ _) hrem
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
  · have hEvenRem : GrassmannEven rem := by
      intro I hI
      by_contra hn
      rcases hdegree I hn with he | he
      · exact hI (he.symm ▸ even_two)
      · exact hI (he.symm ▸ (show Even (4 : ℕ) from ⟨2, rfl⟩))
    have hzRem : grassmannScalarPart 2 rem = 0 := by
      by_contra hn
      rcases hdegree ∅ hn with h | h <;> simp at h
    have h := (witnessLastMode_endpointReadout_degrees
      (a • (-firstBulkDualGeneratorMap 2)) rem hEvenRem).2
    simpa only [read, hzRem, zero_smul, sub_zero] using h

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.47 [`lem:one-insertion-rg`]. At the selected modes of the
common sampled vacuum prefix, the actual signed grid pencil of every
balanced insertion has scalar bound `Cmark * q` and remainder bound
`Cmark * q * N ^ (-1/2)`. The unmarked terminal polynomial is the
same moment of the same vacuum chart. The threshold for that unmarked
chart and both marked constants precede the member, torus, character,
anchor and insertion. -/
theorem witnessEndpoint_sampledMarkedMoment_of_certifiedVacuum
    (H lo hi I cDen sMin sMax : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 0 ≤ I) (hcDen : 0 < cDen) (hsMin : 0 < sMin) (hsMax : 0 < sMax)
    (P : JetFlowConstants) :
    ∃ η Cmark : ℝ, 0 < η ∧ 0 < Cmark ∧
    ∀ (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
      (Hflow : SourceCriticalHistory) (MP : CoefficientRgMatchedFlowParameters) (β : ℝ),
    LastModeSampledTunedHistoryAt D V Hflow MP β → V.PhysicalReal →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, 0 < R.Z j) →
    LastModeSampledF54ShellBudget D g
      (fun j => (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)) H lo P →
    ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    sMin ≤ D.shell.dStar.val → D.shell.dStar.val ≤ sMax →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H →
    let J := S.J + 1
    let s := infraredScale D.shell
    let Z := R.Z
    let t j := Real.sqrt (Z j / Z (j + 1))
    lo ≤ (T.scale : ℝ) * s J → (T.scale : ℝ) * s J ≤ hi →
    (∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) →
    (∀ ν, adaptedInfraredCutoff D J (S.q ν) = 1) →
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
    (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      cDen * Z S.J * momentumNorm q ≤ ‖(Z S.J : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
    let Γ := torusFirstStepModePeriodLattice T
    ∀ (ω : Fin S.discarded → Fin 2) {d b n : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
      (X : Algebra d) (hX : GrassmannEven X)
      (u : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ)
      (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
      (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)) (α γ q : ℝ),
    P.κ * Real.sqrt D.shell.dStar.val ≤ α → 2 * (P.ρ * Real.sqrt D.shell.dStar.val) ≤ γ →
    singleInsertionNorm out α γ x Y ≤ q →
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) → ‖u J‖ < η →
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let momentum i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := coefficientRgRetainedCutoffModes D j momentum
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let κ := P.κ / 2
    let ρ := P.ρ
    let hs j : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hρ : 0 < ρ := zero_lt_one.trans_le P.rho_ge_one
    let hτ (w : Fin 2) (l : ℤ × ℤ) : ‖τ w l‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) l * θ l‖ = 1
      rw [norm_mul, show ‖θ l‖ = 1 by simp [θ, torusFirstStepOrientationCharacter_norm], mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    let ζ j := (Z (j + 1) : ℂ) / (Z j : ℂ)
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1))
        (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1))
          ((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let L i := linearDispersion D.shell (grid i).1 (momentum i)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    (∀ j < J, (P.c₁ / P.cΓ) * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      P.cΓ hρ (hs j) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    (∀ j ≤ J, E j (history (dual X) j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    let mask := Finset.univ.image (grid.symm ∘ S.discardedGridEmbedding ω)
    let select := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘ Fin.natAdd S.discarded
    let scale := Real.sqrt (T.scale : ℝ)
    let a := (t S.J : ℂ)⁻¹
    let v i := if i ∈ mask then
      (Z S.J : ℂ) * ((adaptedInfraredCutoff D J (momentum i) : ℂ) /
        ((Z S.J : ℂ) * L i + (localDispersion D.shell (grid i).1 (momentum i) - L i)))
      else 0
    let ψ := (scale : ℂ) • lastModeGridRestriction select
    let markGrid := ExteriorAlgebra.map (lastModeSpatialGridMap y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) out grid D.shell.p) Y
    let W := finiteVolumeShellMoment (Matrix.diagonal (fun i => a ^ 2 * v i)) LinearMap.id ψ
      (IsNilpotent.exp (readChart J (u J)))
    let U := ExteriorAlgebra.map (a • (-firstBulkDualGeneratorMap 2)) W
    ∃ (z : ℂ) (rem : Algebra 2),
      (∀ mark : ℂ, lastModeCausalGridMoment D Γ θ grid Z (fun j => R.z (j + 1)) t S.J
        mask select scale (X * (1 + mark • markGrid)) =
        Complex.exp (vacuum J) • (U * (1 + mark • (z • 1 + rem)))) ∧
      ‖z‖ ≤ Cmark * q ∧
      witnessLastModeAlgebraMass rem ≤ Cmark * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I rem ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  obtain ⟨bModes, Lcap, B, K, hLcap, hB, hK, geometry⟩ :=
    LastModeMovingCoordinates.sampledWitnessStopGeometry_of_commonBounds H lo hi I cDen hH hlo hhi hI hcDen P
  obtain ⟨η, Cstop, hη, hCstop, stop⟩ :=
    witnessEndpoint_sampledCertifiedStop_of_vacuumPrefix H lo P bModes B hi Lcap sMin sMax
      hB hlo hhi hLcap hsMin hsMax
  obtain ⟨G, hG, gridReadout⟩ := witnessEndpoint_sampledGridMoment_of_certifiedVacuumPencil
  let Cmark := max 1 G * Cstop
  refine ⟨η / (K + 1), Cmark, div_pos hη (by positivity), by
      dsimp only [Cmark]
      exact mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hCstop, ?_⟩
  intro D V Hflow MP β hHistory hV R Dh g hZ hbudget hI' hlo' hhi' T y S hshape J s Z t hloStop hhiStop
    hq hplateau hnear hden Γ ω d b n grid site X hX u vacuum cut out Y hY hd x α γ q hα hγ hnorm
    hu huSmall θ τ momentum active E κ ρ hs hρ hτ ζ A readChart C f L kinetic dual history hsmall
    horder hvac hprefix mask select scale a v ψ markGrid W U
  have hr : |Z (S.J + 1) / Z S.J - 1| ≤ P.ε₀ := by
    have h := (hbudget.2.1 S.J).1
    change ‖(Z (S.J + 1) : ℂ) / (Z S.J : ℂ) - 1‖ ≤ P.ε₀ at h
    simpa only [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using h
  have ha : ‖a‖ ≤ 2 := by
    change ‖(↑√(Z S.J / Z (S.J + 1)) : ℂ)⁻¹‖ ≤ 2
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_inv, inv_div]
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2
    have hε : P.ε₀ ≤ 1 / 96 := P.epsilon_le.trans (min_le_left _ _)
    linarith [(abs_le.mp hr).2]
  let gd i :=
    let k := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let L := linearDispersion D.shell (ω i) k
    (Z S.J : ℂ) * ((adaptedInfraredCutoff D J k : ℂ) /
      ((Z S.J : ℂ) * L + (localDispersion D.shell (ω i) k - L)))
  let discard := Finset.univ.filter (fun i => gd i ≠ 0)
  let e : Fin discard.card ↪ Fin S.discarded :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe discard)).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩
  let embed := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
  let gTerminal (i : Fin discard.card) := a ^ 2 * (gd (e i) / (T.scale : ℂ))
  obtain ⟨hb, hsupp, hactive, hg, hgscale, hmem, hselect, hmom, hread⟩ :=
    geometry D hI' (Z S.J) (hZ S.J) a ha
      S hshape hloStop hhiStop hq hplateau hnear hden ω grid
  have hreadSmall : ‖ExteriorAlgebra.map
      ((diracScalarGeneratorMap (scale : ℂ) id id).comp (lastModeGridRestriction embed))
      (readChart J (u J))‖ < η := by
    have hscale : K * ‖u J‖ ≤ (K + 1) * ‖u J‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    have hlt := (lt_div_iff₀ (show 0 < K + 1 by positivity)).mp huSmall
    rw [mul_comm] at hlt
    exact (hread (u J) (hu J le_rfl)).trans_lt (hscale.trans_lt hlt)
  have hθ (l : ℤ × ℤ) : ‖θ l‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  have hA (j : ℕ) : WitnessGridChartBalanced (A j) ∧ E j (kinetic j) = E j (readChart j (A j)) := by
    cases j with
    | zero =>
      refine ⟨by simp [A, WitnessGridChartBalanced], ?_⟩
      change E 0 0 = E 0 (readChart 0 0)
      have hzero := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s 0) 0 0
      rw [zero_add, left_eq_add] at hzero
      exact congrArg (E 0) hzero.symm
    | succ j =>
      let z := (R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))
      let chart := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1)) z
      obtain ⟨hbal, _, he⟩ :=
        lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) z
      refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s (j + 1)) hρ
        (hs (j + 1)) chart hbal, ?_⟩
      have he' := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
        (s (j + 1)) hρ (hs (j + 1)) chart
        ((witnessGridChartBalanced_iff_decode Γ κ ρ (s (j + 1)) hρ (hs (j + 1)) chart).mp hbal) hτ
      change E (j + 1) (kinetic (j + 1)) =
        E (j + 1) (readChart (j + 1) (witnessGridChartAlternating Γ τ hτ κ ρ
          (s (j + 1)) hρ (hs (j + 1)) chart))
      rw [show readChart (j + 1) _ = readChart (j + 1) chart from he']
      exact he.symm
  have hEven : GrassmannEven (dual X) := by
    rw [grassmannEven_iff_parityMap]
    change parityMap _ (ExteriorAlgebra.map _ X) = _
    rw [parityMap_exteriorMap, (grassmannEven_iff_parityMap _).mp hX]
  have hα' : 2 * κ * Real.sqrt D.shell.dStar.val ≤ α := by
    change 2 * (P.κ / 2) * Real.sqrt D.shell.dStar.val ≤ α
    rw [show 2 * (P.κ / 2) = P.κ by ring]
    exact hα
  obtain ⟨z, rem, hStop, hz, hrem, hdegree⟩ :=
    stop D V Hflow MP β hHistory hV hZ
      (witnessSampledCertifiedZ_ratio D Hflow hZ ▸ hbudget)
      T hshape y J hloStop hhiStop hlo' hhi' grid site (dual X)
      cut out Y hY hd x u A vacuum α γ q hα' hγ hnorm hsmall hu (fun j _ => (hA j).1)
      hEven hprefix (fun j _ => (hA j).2) horder hvac
      hb embed (fun i => a ^ 2 * v i) gTerminal hsupp hactive hg hgscale hmem hmom hreadSmall
  let Xmark (mark : ℂ) := X * (1 + mark • markGrid)
  let seed (mark : ℂ) := dual (Xmark mark)
  have hseed (mark : ℂ) : seed mark =
      dual X * (1 + mark • ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
        (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) out grid D.shell.p)) Y) := by
    simp only [seed, Xmark, map_mul, map_add, map_one, map_smul, markGrid, dual,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hselect' : (embed : Fin (discard.card + 2) → Fin d) ∘ Fin.natAdd discard.card = select := hselect
  have hPencil (mark : ℂ) :
      finiteVolumeShellMoment (Matrix.diagonal (fun i => a ^ 2 * v i)) LinearMap.id ψ
        (history (seed mark) J) = Complex.exp (vacuum J) • (W * (1 + mark • (z • 1 + rem))) := by
    rw [hseed]
    dsimp only [ψ, W]
    rw [← hselect']
    exact hStop mark
  obtain ⟨hGrid, hMass⟩ := gridReadout D Hflow hZ H lo P hbudget Γ θ grid S.J mask select scale
    Xmark (Complex.exp (vacuum J)) z W rem hPencil
  let read := ExteriorAlgebra.map (a • (-firstBulkDualGeneratorMap 2))
  have hq₀ : 0 ≤ q := by
    have hγ₀ : 0 ≤ γ := (show 0 ≤ 2 * (P.ρ * Real.sqrt D.shell.dStar.val) by positivity).trans hγ
    exact (show 0 ≤ singleInsertionNorm out α γ x Y by unfold singleInsertionNorm; positivity).trans hnorm
  refine ⟨z, read rem, hGrid, hz.trans ?_, hMass.trans ?_, ?_⟩
  · dsimp only [Cmark]
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hCstop.le hq₀) (le_max_left _ _)
  · dsimp only [Cmark]
    rw [show max 1 G * Cstop * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) =
      max 1 G * (Cstop * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ))) by ring]
    exact mul_le_mul (le_max_right _ _) hrem
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
  · have hEvenRem : GrassmannEven rem := by
      intro I hI
      by_contra hn
      rcases hdegree I hn with he | he
      · exact hI (he.symm ▸ even_two)
      · exact hI (he.symm ▸ (show Even (4 : ℕ) from ⟨2, rfl⟩))
    have hzRem : grassmannScalarPart 2 rem = 0 := by
      by_contra hn
      rcases hdegree ∅ hn with h | h <;> simp at h
    have h := (witnessLastMode_endpointReadout_degrees
      (a • (-firstBulkDualGeneratorMap 2)) rem hEvenRem).2
    simpa only [read, hzRem, zero_smul, sub_zero] using h

end TiltedIsing.Impl.Transfer
