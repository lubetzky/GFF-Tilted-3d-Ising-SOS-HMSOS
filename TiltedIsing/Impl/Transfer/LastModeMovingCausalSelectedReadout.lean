-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded

/-! # Selected polynomial of the moving causal grid prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Restore the accumulated chart vacuum without integrating the surviving
fields (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The equality holds in the grid exterior algebra
and can be passed to a partial moment on the two selected modes. -/
theorem witnessGridChartProjectedHistory_unnormalized_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (last : ℕ)
    (hU₀ : WitnessGridChartBalanced U₀)
    (hA : ∀ j < last, WitnessGridChartBalanced (A j)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let read := fun j => finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let C := fun j => finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let P : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
    let U := witnessGridChartProjectedHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A U₀
    let T := fun j => finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j)
    let vacuum := fun j r => grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (P j) (read j (U j + A j)) r)
    (∀ j < last, Summable (fun r => ‖T j r‖)) →
    (∀ j < last, Summable (fun r => ‖vacuum j r‖)) →
    witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) P
        (fun j => read j (A j)) (IsNilpotent.exp (read 0 U₀)) last =
      Complex.exp (∑ j ∈ Finset.range last, ∑' r, vacuum j r) •
        IsNilpotent.exp (read last (U last)) := by
  intro τ hτ read C P U T vacuum hsum hv
  obtain ⟨hZ, hVac⟩ := witnessGridChartProjectedHistory_eq_partition_of_summable
    Γ p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ hhalf ζ t ht A U₀ last hU₀ hA hτ hsum hv
  rw [witnessUnnormalizedShellHistory_eq_of_vacuumIncrements C (fun _ => LinearMap.id) P
      (fun j => read j (A j)) (IsNilpotent.exp (read 0 U₀)) (fun j => ∑' r, vacuum j r)
      last hVac,
    (hZ last le_rfl).2]

set_option backward.isDefEq.respectTransparency false in
/-- Read the selected polynomial of the moving causal grid prefix, retaining
the bare-shell and subsequent connected vacuum factors. The terminal
covariance is masked to the discarded modes and the second argument of
the partial moment is the rescaled selected field map (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.causalSelectedMoment_eq_of_chartReadouts
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff) (c : ℝ) {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (ω : Fin S.discarded → Fin 2) (J : ℕ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) :
      let P₀ := sourceFastSetup S.family S.member
      let V₀ := witnessSpatialInteraction D β ξ hT cut y c out
      let Cuv := witnessMovingPhysicalSiteCovariance T S.family S.member y
      let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional Cuv) V₀
      let Γ := torusFirstStepModePeriodLattice T
      let P := M.infrared
      let τ := finiteVolumeBBFFlavorTwist P.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e := grid.symm ∘ S.discardedGridEmbedding ω
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let χ j q := (adaptedInfraredCutoff P (j + 1) q : ℂ)
      let L ν := linearDispersion P.shell ν
      let R ν q := localDispersion P.shell ν q - L ν q
      let g := criticalCausalShells (criticalHalfCutoff P)
        (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
        (fun j => if j = 0 then 0 else z (j - 1)) Z false
      let t := M.torusHistory.fieldScale
      let C j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t j ^ 2 * g (j + 1) ν q)
      let A j := bilinearForm d (finiteVolumeBBFGridCovariance Γ τ grid
        (fun ν q => if χ j q = 0 then 0 else -(z j : ℂ) * L ν q))
      let terminal ν q := (Z J : ℂ) * (χ J q / ((Z J : ℂ) * L ν q + R ν q))
      let terminalCov := Matrix.diagonal fun i : Fin d =>
        if i ∈ Finset.univ.image e then terminal (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))
        else 0
      let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
      let C₀ := grassmannScalarPart n W
      let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out grid P.shell.p
      let a (i : Fin d) :=
        witnessMovingCompensatingJet P₀ (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
      let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
        bilinearForm d (Matrix.diagonal a))
      let bare := finiteVolumeShellMoment (finiteVolumeBBFGridCovariance Γ τ grid (g 0))
        LinearMap.id LinearMap.id X
      ∀ {m : ℕ} (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
        (hθ : ∀ x, ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1)
        (hτ : ∀ ν x, ‖τ ν x‖ = 1) (κ ρ : ℝ) (cΓ : ℕ → ℝ)
        (hρ : 0 < ρ) (hcΓ : ∀ j, 0 < cΓ j)
        (initial : FiniteVolumeJetChart Γ) (correction : ℕ → FiniteVolumeJetChart Γ)
        (bareLog : ℂ),
      let s j := infraredScale P.shell (j + 1)
      let hs : ∀ j, 0 < s j := fun j => div_pos P.shell.dStar.property (by positivity)
      let ζ j := 1 + M.torusHistory.z (j + 1)
      let shell j ν q := t j ^ 2 * g (j + 1) ν q
      let read j := finiteVolumeBBFGridChartPolynomial Γ P.shell.p τ grid κ ρ (s j)
      let U := witnessGridChartProjectedHistory Γ d τ hτ shell κ ρ s cΓ hρ hs ζ correction initial
      let order j r := finiteVolumeBBFGridOrderChart Γ d τ (shell j) κ ρ (s j) (cΓ j)
        hρ (hs j) (ζ j) (U j + correction j) r
      let vacuum j r := grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (C j) (t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
          (read j (U j + correction j)) r)
      WitnessGridChartBalanced initial →
      (∀ j < J, WitnessGridChartBalanced (correction j)) →
      bare = Complex.exp bareLog • IsNilpotent.exp (read 0 initial) →
      (∀ j < J, read j (correction j) = A j) →
      (∀ j < J, Summable (fun r => ‖order j r‖)) →
      (∀ j < J, Summable (fun r => ‖vacuum j r‖)) →
      let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
        Fin.natAdd S.discarded
      let ψ := (Real.sqrt (T.scale : ℝ) : ℂ) • lastModeGridRestriction selected
      let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
      let Q := finiteVolumeShellMoment terminalCov LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A bare J)
      WitnessGridChartBalanced (U J) ∧
        Q = Complex.exp (bareLog + ∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
          finiteVolumeShellMoment terminalCov LinearMap.id ψ (IsNilpotent.exp (read J (U J))) := by
  intro P₀ V₀ Cuv moment Γ P τ e Z z χ L R g t C A terminal terminalCov W C₀ φ a X bare
    m site hθ hτ κ ρ cΓ hρ hcΓ initial correction bareLog s hs ζ shell read U order vacuum
    hInitial hCorrection hBare hA hOrder hVac selected ψ f Q
  have ht (j : ℕ) : t j ^ 2 = (ζ j)⁻¹ := by
    have he := M.torusHistory.fieldScale_sq j
    rw [M.torusHistory.z_recursion j] at he
    have hZ := M.torusHistory.Z_ne_zero j
    have hζ : ζ j ≠ 0 := by
      intro hz
      exact M.torusHistory.Z_ne_zero (j + 1)
        (by rw [M.torusHistory.z_recursion j, show 1 + M.torusHistory.z (j + 1) = 0 from hz, mul_zero])
    rw [← one_div]
    apply (eq_div_iff hζ).2
    apply mul_left_cancel₀ hZ
    calc
      M.torusHistory.Z j * (t j ^ 2 * ζ j) =
          t j ^ 2 * (M.torusHistory.Z j * ζ j) := by ac_rfl
      _ = M.torusHistory.Z j := he
      _ = M.torusHistory.Z j * 1 := (mul_one _).symm
  obtain ⟨hChart, _⟩ := witnessGridChartProjectedHistory_eq_partition_of_summable
    Γ P.shell.p (torusFirstStepOrientationCharacter y)⁻¹ hθ grid site shell κ ρ s cΓ
    hρ hs hcΓ (fun j => infraredScale_succ P.shell (j + 1)) ζ t ht correction initial J
    hInitial hCorrection hτ hOrder hVac
  have hprefix := witnessGridChartProjectedHistory_unnormalized_of_summable
    Γ P.shell.p (torusFirstStepOrientationCharacter y)⁻¹ hθ grid site shell κ ρ s cΓ
    hρ hs hcΓ (fun j => infraredScale_succ P.shell (j + 1)) ζ t ht correction initial J
    hInitial hCorrection hτ hOrder hVac
  let X₀ := IsNilpotent.exp (read 0 initial)
  have hhistory (j : ℕ) (hj : j ≤ J) :
      witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A bare j =
        Complex.exp bareLog • witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f
          (fun k => read k (correction k)) X₀ j := by
    induction j with
    | zero => exact hBare
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      simp only [witnessUnnormalizedShellHistory, ih hj'.le, hA j hj', smul_mul_assoc,
        finiteVolumeShellMoment, map_smul]
  refine ⟨(hChart J le_rfl).1, ?_⟩
  change finiteVolumeShellMoment terminalCov LinearMap.id ψ
    (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A bare J) = _
  change witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f
    (fun j => read j (correction j)) X₀ J =
      Complex.exp (∑ j ∈ Finset.range J, ∑' r, vacuum j r) •
        IsNilpotent.exp (read J (U J)) at hprefix
  rw [hhistory J le_rfl, hprefix]
  unfold finiteVolumeShellMoment
  simp only [map_smul, smul_smul, Complex.exp_add]

end TiltedIsing.Impl.Transfer
