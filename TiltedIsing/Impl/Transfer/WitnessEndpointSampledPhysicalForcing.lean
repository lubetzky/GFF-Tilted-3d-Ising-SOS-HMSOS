-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedShell
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledAnchoredSeed
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledArbitraryForcing
import Mathlib.Tactic

/-! # Forcing from the signed physical insertion on the sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The initial jet and forcing for every signed balanced insertion on one
sampled prefix (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The ordinary chart includes the finite
kinetic correction. The support is quantified inside the fixed prefix. -/
@[expose] def WitnessSampledInsertionForcingOnShellPrefix
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (Zref : ℕ → ℝ) (P : JetFlowConstants) (C : ℝ)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ) {m d : ℕ}
    (site : Fin m ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (U : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) : Prop :=
  let Γ := torusFirstStepModePeriodLattice T
  let κ := P.κ / 2
  let ρ := P.ρ
  let Λ := P.c₁ / P.cΓ
  let s := infraredScale D.shell
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let t (j : ℕ) : ℂ := Real.sqrt (Zref j / Zref (j + 1))
  ∀ {n : ℕ} (cut : TorusFirstStepCutoff)
      (spatial : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
      (x : QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra n),
    SpatialKernelColourBalanced spatial Y → n ≤ d →
    ∀ a c q : ℝ, 2 * κ * Real.sqrt (s 0) ≤ a → 2 * (ρ * Real.sqrt (s 0)) ≤ c →
    singleInsertionNorm spatial a c x Y ≤ q →
    let I := FiniteVolumeBBFSiteWordIndex Γ d
    let anchor := torusFirstStepModeQuotientEquiv T x.1
    let c₀ j := witnessEndpointSampledOrdinaryCoefficient Γ τ κ ρ (s j) (U j) (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let G j := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (site i) (site l)
    let out j r (a : I → ℂ) (i : I) :=
      witnessEndpointSampledRetainedCoefficients Γ (G j) idx idx (r := r) (c₀ j) a (t j) i
    let created j (a : I → ℂ) (i : I) :=
      witnessEndpointSampledSingletonContraction Γ (G j) idx idx (c₀ j) a (t j) i +
        ∑' r : ℕ, out j (r + 1) a i
    let active j := coefficientRgRetainedCutoffModes D j (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
    let ψ j (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
      finiteVolumeActiveModeProjection (active j) (finiteVolumeBBFGridField Γ grid α χ)
    let word (F : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) (i : I) :=
      ((finiteVolumeBBFSiteWord i).map (fun l =>
        ExteriorAlgebra.ι ℂ (finiteVolumeBBFSiteField Γ τ F l.1.1 l.1.2 l.2))).prod
    let node j := word (ψ j)
    let mass j (a : I → ℂ) := s j * ∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j)
      anchor (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖a i‖
    let Z := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
      (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) spatial grid D.shell.p)) Y
    ∃ (a₀ initialJet : I → ℂ) (a : ℕ → I → ℂ) (lift : ℕ → Q[Γ] → ℤ × ℤ),
      (∀ i, a₀ i ≠ 0 → InfraredBalancedLabels i.2.1) ∧
      (∑ i, a₀ i • word (finiteVolumeBBFGridField Γ grid) i) = Z - grassmannScalarPart d Z • 1 ∧
      (∑ i, (∑' r : ℕ, out 0 r a₀ i) • node 1 i) =
        (∑ i, initialJet i • node 1 i) + ∑ i, a 0 i • node 1 i ∧
      (∀ i, initialJet i ≠ 0 → InfraredBalancedLabels i.2.1 ∧
        witnessEndpointSampledIsQuadraticJet i ∧
          ∀ l, (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 = anchor) ∧
      mass 1 initialJet ≤ C * q ∧
      (∀ j ≤ J,
        (∀ i, a j i ≠ 0 → InfraredBalancedLabels i.2.1 ∧ ¬ witnessEndpointSampledIsQuadraticJet i) ∧
        mass (1 + j) (a j) ≤ C * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) ∧
      ∀ j < J,
        (∀ p, (lift j p : Q[Γ]) = p) ∧
        (∀ p, ‖rgIntegerDisplacement (lift j p)‖ = finiteVolumeJetDistance Γ p) ∧
        let lifts (i : I) (l : Fin (i.1.val + 2)) :=
          lift j ((finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).2 - anchor)
        let jet := witnessEndpointSampledLocalJet Γ τ anchor lifts (created (1 + j) (a j))
        (∑ i, (∑' r : ℕ, out (1 + j) r (a j) i) • node (1 + j + 1) i) =
          (∑ i, jet i • node (1 + j + 1) i) + ∑ i, a (j + 1) i • node (1 + j + 1) i ∧
        mass (1 + j + 1) jet ≤
          (C / 16) * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)

/-- Uniform signed insertion forcing from the actual shell series and
positive field normalizations, with no auxiliary matched output. -/
@[expose] def WitnessSampledPhysicalForcingOnShellsAt
    (P : JetFlowConstants) (sMin r C : ℝ) : Prop :=
  ∀ {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
    (Zref : ℕ → ℝ) (_hZref : ∀ j, 0 < Zref j)
    (H lo : ℝ),
    LastModeSampledF54ShellBudget D g
      (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ)) H lo P →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (y : Fin 3 → ℂ) (J : ℕ), lo ≤ (T.scale : ℝ) * infraredScale D.shell (1 + J) →
    let Γ := torusFirstStepModePeriodLattice T
    let Λ := P.c₁ / P.cΓ
    let s := infraredScale D.shell
    sMin ≤ s 0 →
    ∀ {m d : ℕ}, 0 < d →
      ∀ (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (U : ℕ → FiniteVolumeJetChart Γ),
      (∀ j ≤ J, WitnessGridChartBalanced (U j) ∧ Λ * ‖U j‖ / 2 ≤ r) →
      WitnessSampledInsertionForcingOnShellPrefix D g Zref P C T y J site grid U

/-- The same prefix estimate specialized to a full sampled matched output. -/
@[expose] def WitnessSampledPhysicalForcingAt (P : JetFlowConstants) (sMin r C : ℝ) : Prop :=
  ∀ {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ),
    LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ)) H lo P →
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    ∀ (y : Fin 3 → ℂ) (J : ℕ), lo ≤ (T.scale : ℝ) * infraredScale D.shell (1 + J) →
    let Γ := torusFirstStepModePeriodLattice T
    let Λ := P.c₁ / P.cΓ
    let s := infraredScale D.shell
    sMin ≤ s 0 →
    ∀ {m d : ℕ}, 0 < d →
      ∀ (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (U : ℕ → FiniteVolumeJetChart Γ),
      (∀ j ≤ J, WitnessGridChartBalanced (U j) ∧ Λ * ‖U j‖ / 2 ≤ r) →
      WitnessSampledInsertionForcingOnShellPrefix D O.normalizedShells O.referenceNormalization P C
        T y J site grid U

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 5.47 [`lem:one-insertion-rg`]. Every balanced physical
insertion of anchored norm at most `q` supplies signed sampled rows
of the same scalar-free seed. Its first outgoing local jet costs
`C * q`. The exact outgoing representative has an irrelevant
component, whose further sampled evolution supplies local forcing
bounded by `C * q * 2^(-3j/4)`. The same torus, twist, active
cutoff, and field rescaling are used across the seed and the forcing.
The constants follow the common shell budget and outer scale lower
bound and precede the member, torus, twist, anchor, and insertion. -/
theorem witnessEndpoint_sampledPhysicalForcing_of_shellBudget :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (P : JetFlowConstants), P.κ / 2 ≤ c →
      let K := 1 + 64 * B * (128 / (P.κ / 2) ^ 2)
      let b := 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2
      K * b ≤ 1 / 16 →
      ∀ sMin : ℝ, 0 < sMin →
      ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ 0 < C ∧
      WitnessSampledPhysicalForcingOnShellsAt P sMin r C := by
  obtain ⟨B, c, hB, hc, force⟩ := witnessEndpoint_sampledArbitraryForcing_of_chartBounds
  refine ⟨B, c, hB, hc, ?_⟩
  intro P hκ K b hbudgetDegree sMin hsMin
  obtain ⟨r, C₀, hr, hr₃₂, hC₀, bound⟩ := force P hκ hbudgetDegree
  let C := C₀ / sMin
  refine ⟨r, C, hr, hr₃₂, div_pos hC₀ hsMin, ?_⟩
  unfold WitnessSampledPhysicalForcingOnShellsAt
  intro D g Zref hZref H lo hbudget T hT y J hStop Γ Λ s hs m d hd site grid U hU
  unfold WitnessSampledInsertionForcingOnShellPrefix
  intro _Γ κ ρ _Λ _s θ _τ _t n cut spatial x Y hY hn a c q ha hc' hq I anchor c₀ idx
    G out created active ψ word node mass Z
  obtain ⟨a₀, hbal, hZ, hmass⟩ := witnessEndpoint_sampledAnchoredSeed_of_balancedInsertion
    y cut spatial grid D.shell.p x Y hY hn a c κ ρ (s 0) sMin q (half_pos P.κ_pos).le
    (zero_le_one.trans P.rho_ge_one) hsMin hs ha hc' hq
  have hθ (z : ℤ × ℤ) : ‖θ z‖ = 1 := by simp [θ, torusFirstStepOrientationCharacter_norm]
  obtain ⟨initialJet, marks, lift, hread, hjetSupport, hjet, hrest, hstep⟩ :=
    bound g Zref hZref H lo hbudget T hT θ hθ 0 J hStop hd site grid anchor U
      (by simpa only [Nat.zero_add] using hU) a₀ hbal
  have hj : C₀ * mass 0 a₀ ≤ C * q := by
    calc
      _ ≤ C₀ * (q / sMin) := mul_le_mul_of_nonneg_left hmass hC₀.le
      _ = _ := by dsimp only [C]; ring
  refine ⟨a₀, initialJet, marks, lift, hbal, hZ, hread, hjetSupport, hjet.trans hj, ?_, ?_⟩
  · intro j hj'
    exact ⟨(hrest j hj').1, (hrest j hj').2.trans (mul_le_mul_of_nonneg_right hj (by positivity))⟩
  · intro j hj'
    obtain ⟨hp, hd', heq, hmass'⟩ := hstep j hj'
    refine ⟨hp, hd', heq, hmass'.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      C₀ / 16 * mass 0 a₀ = (C₀ * mass 0 a₀) / 16 := by ring
      _ ≤ (C * q) / 16 := div_le_div_of_nonneg_right hj (by norm_num)
      _ = C / 16 * q := by ring

/-- The physical forcing estimate at the shells of a sampled matched output. -/
theorem witnessEndpoint_sampledPhysicalForcing_of_chartBounds :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ (P : JetFlowConstants), P.κ / 2 ≤ c →
      let K := 1 + 64 * B * (128 / (P.κ / 2) ^ 2)
      let b := 4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2
      K * b ≤ 1 / 16 →
      ∀ sMin : ℝ, 0 < sMin →
      ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ 0 < C ∧
      WitnessSampledPhysicalForcingAt P sMin r C := by
  obtain ⟨B, c, hB, hc, force⟩ := witnessEndpoint_sampledPhysicalForcing_of_shellBudget
  refine ⟨B, c, hB, hc, fun P hκ hdegree sMin hsMin => ?_⟩
  obtain ⟨r, C, hr, hrCap, hC, hforce⟩ := force P hκ hdegree sMin hsMin
  exact ⟨r, C, hr, hrCap, hC, fun O =>
    hforce O.normalizedShells O.referenceNormalization O.referenceNormalization_pos⟩

end TiltedIsing.Impl.Transfer
