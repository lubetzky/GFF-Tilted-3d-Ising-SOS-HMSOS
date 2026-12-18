-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSiteWords
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkPeriodization
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellVacuumRows
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # The two-slot hybrid input and its readout as a split grid vacuum row

The prepared input of
torus shell `k` is `B_k = F.bulk k V + F.periodizedSource k δ`, restricted to
the retained modes of shell `k`. The translation-covariant background `V` is
read by the bulk readout (one leg pinned, the volume supplied separately);
only the source-dependent raw kernel `δ` is periodized in every leg.

Readout bridge at every order `r`, the
connected vacuum coefficient of shell `k` at order `r + 1` read from `B_k`
equals `hmsosSampledShell_gridVacuumRow` of the relative periodized chart
`U` of `V` and the phased absolute site-word row `P` of `δ` (with its
factorial), on the Hmsos shells `physicalT3HybridSampledShells` of the
hybrid covariance. The centered form follows by subtracting the row at the
zero-source field. The only hypothesis on `δ` is that it vanishes in odd
degree (absolute words have even length).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### A split grid vacuum row is a scalar connected coefficient -/

private theorem absoluteWords_scalar_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (v : JetLeg × Q[Γ] → GeneratorSpace d) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    grassmannScalarPart d (hmsosSampledShell_absoluteWordPolynomial Γ v K) = 0 := by
  classical
  unfold hmsosSampledShell_absoluteWordPolynomial
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro q _
  rw [map_smul]
  have h : grassmannScalarPart d (ExteriorAlgebra.ιMulti ℂ _ (v ∘ q.2)) = 0 := by
    change (monomialBasis d).coord ∅ (ExteriorAlgebra.ιMulti ℂ _ (v ∘ q.2)) = 0
    exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by simp)
  rw [h, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- On Hmsos shells without kinetic correction, the split grid vacuum row
of a balanced chart `U` and absolute words `K` is the scalar connected
coefficient at order `r + 1` of any input `X` with the same active
projection as the chart and word polynomial. -/
theorem hmsosSampledShell_gridVacuumRow_eq_ordinaryLog_of_activeInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j r : ℕ) (X : Algebra d)
    (hnest : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (hkin : G.kinetic j = 0)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let wave (l : JetLeg × Q[Γ]) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    E X = E (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K) →
    hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U K r =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional (Matrix.diagonal (G.eigenvalue j))) X) (r + 1) := by
  intro τ wave E hX
  have hb : bilinearForm d (G.kinetic j) = 0 := by
    rw [hkin]
    simp [bilinearForm]
  have hV : E (X + bilinearForm d (G.kinetic j)) = E
      (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        hmsosSampledShell_absoluteWordPolynomial Γ wave K) := by
    rw [hb, add_zero]
    exact hX
  have he := G.logOrder_eq_gridVacuum_add_words_of_activeInput Γ p θ hθ grid site j r X
    hnest hcov κ ρ s hρ hs U hU K hV
  have hone : grassmannScalarPart d (1 : Algebra d) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
  have hscalar := congrArg (grassmannScalarPart d) he
  simp only [map_add, map_smul, hone, smul_eq_mul, mul_one, absoluteWords_scalar_zero,
    add_zero] at hscalar
  rw [← hscalar]
  unfold HmsosCanonicalSampledShells.logOrder
  rw [hb, add_zero, grassmannScalarPart_eq_augmentation]
  let aug : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  change aug _ = _
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  rw [firstSourceExternalMomentSeries_map]
  apply PowerSeries.ext
  intro m
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  congr 1
  rw [show aug ((G.expectation j : Algebra d →ₗ[ℂ] Algebra d) (X ^ m)) = grassmannScalarPart d
      (finiteVolumeShellMoment (Matrix.diagonal (G.eigenvalue j)) LinearMap.id
        (G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))) (X ^ m)) by
    rw [grassmannScalarPart_eq_augmentation]
    rfl]
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-! ### The two-slot input on the physical grid -/

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The two-slot prepared input of torus shell `k`:
the bulk readout of the translation-covariant background `V` plus the phased
periodization of the source-dependent raw kernel `δ`, restricted to the
retained modes of shell `k`. -/
@[expose] def physicalT3HybridPreparedTwoSlot (k : ℕ)
    (V : JetKernel (physicalNativeShellChart A).shell.p) (δ : Raw) : Algebra G.modes :=
  ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
    ((physicalKernelGrid G A).bulk k V + (physicalKernelGrid G A).periodizedSource k δ)

/-- The retained modes of shell `k` on the physical grid. -/
@[expose] def physicalT3RetainedModes (k : ℕ) : Finset (Fin G.modes) :=
  coefficientRgRetainedCutoffModes (physicalNativeShellChart A) k
    (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist (physicalNativeShellChart A)) ∘ G.grid)

/-- The hybrid torus shells as Hmsos sampled shells: retained modes, the
diagonal of the hybrid covariance, unit field scale and no kinetic term (the
prepared input already carries the kinetic subtraction). -/
@[expose] def physicalT3HybridSampledShells : HmsosCanonicalSampledShells G.modes where
  active := physicalT3RetainedModes G A
  eigenvalue k i := physicalT3HybridCovariance G A u k i i
  fieldScale _ := 1
  kinetic _ := 0

private theorem physicalTorusGridMatrix_diag (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) :
    Matrix.diagonal (fun i => physicalTorusGridMatrix G A k h i i) =
        physicalTorusGridMatrix G A k h ∧
      ∀ i, i ∉ physicalT3RetainedModes G A k → physicalTorusGridMatrix G A k h i i = 0 := by
  classical
  let D := physicalNativeShellChart A
  let Γ := torusFirstStepModePeriodLattice T
  let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
  let g := criticalComplexShells D (physicalShellRatio h) false k
  have hC : physicalTorusGridMatrix G A k h =
      Matrix.diagonal (fun i => g (G.grid i).1 (q i)) :=
    physicalTorusGridMatrix_eq_grid G A k h
  rw [hC]
  refine ⟨by simp [Matrix.diagonal_apply_eq], fun i hi => ?_⟩
  rw [Matrix.diagonal_apply_eq]
  have hzero : adaptedInfraredCutoff D k (q i) = 0 := by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hnext : adaptedInfraredCutoff D (k + 1) (q i) = 0 := by
    by_contra hn
    exact hi (coefficientRgRetainedCutoffModes_succ_subset D k q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  simp only [g, criticalComplexShells, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff, hzero, hnext, sub_self, Complex.ofReal_zero, zero_div, mul_zero]

/-- The hybrid covariance of shell `k` is diagonal and vanishes off the
retained modes of shell `k`. -/
theorem physicalT3HybridCovariance_diag (k : ℕ) :
    Matrix.diagonal ((physicalT3HybridSampledShells G A u).eigenvalue k) =
        physicalT3HybridCovariance G A u k ∧
      ∀ i, i ∉ (physicalT3HybridSampledShells G A u).active k →
        (physicalT3HybridSampledShells G A u).eigenvalue k i = 0 := by
  cases k with
  | zero => exact physicalTorusGridMatrix_diag G A 0 _
  | succ k => exact physicalTorusGridMatrix_diag G A (k + 1) _

/-- The phased absolute site-word row of a raw kernel on the physical grid. -/
@[expose] def physicalT3SourceWordRow (δ : Raw) :
    HmsosSampledShellAbsoluteWord (torusFirstStepModePeriodLattice T) G.modes → ℂ :=
  (physicalKernelGrid G A).sourceWordRow δ

set_option backward.isDefEq.respectTransparency false in
/-- Readout bridge. The connected vacuum coefficient of torus shell `k` at
order `r + 1`, read from the two-slot input of a finite-norm background `V`
and a raw kernel `δ` vanishing in odd degree, is the split grid vacuum row of
the relative periodized chart of `V` and the phased absolute site-word row
of `δ`, on the hybrid Hmsos shells. -/
theorem physicalT3PreparedVacuumOrder_twoSlot_eq_gridVacuumRow
    (k r : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (V : JetKernel (physicalNativeShellChart A).shell.p)
    (hV : V.FiniteAt κ ρ (infraredScale (physicalNativeShellChart A).shell k))
    (δ : Raw) (hodd : ∀ i (a : Fin (2 * i + 3) → JetLeg) x, δ (2 * i + 3) a x = 0)
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let D := physicalNativeShellChart A
    physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedTwoSlot G A k V δ) k (r + 1) =
      hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice T) (G.flavorTwist D)
        G.grid site (physicalT3HybridSampledShells G A u) k κ ρ (infraredScale D.shell k)
        (G.periodize D hκ hρ k V hV) (physicalT3SourceWordRow G A δ) r := by
  intro D
  let Γ := torusFirstStepModePeriodLattice T
  let F := physicalKernelGrid G A
  let H := physicalT3HybridSampledShells G A u
  let s := infraredScale D.shell k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let θ : AddChar (ℤ × ℤ) ℂ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ : ∀ x, ‖θ x‖ = 1 := fun x => by simp [θ, torusFirstStepOrientationCharacter_norm]
  let τc : (m : ℕ) → (Fin (m + 2) → JetLeg) → Fin (m + 1) → AddChar Γ ℂ :=
    fun _ a i => finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a i.succ).1
  have hτc : ∀ m a i γ, ‖τc m a i γ‖ = 1 := fun _ a i γ =>
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (a i.succ).1 γ
  let U := G.periodize D hκ hρ k V hV
  have hUdef : U = V.periodizedChart Γ τc hτc κ ρ s hκ hρ hs hV := rfl
  have hU : WitnessGridChartBalanced U := by
    rw [hUdef]
    exact witnessGridChart_periodizedChart_balanced V Γ τc hτc κ ρ s hκ hρ hs hV
  obtain ⟨hdiag, hcov⟩ := physicalT3HybridCovariance_diag G A u k
  have hnest : H.active (k + 1) ⊆ H.active k :=
    coefficientRgRetainedCutoffModes_succ_subset D k _
  let wave (l : JetLeg × Q[Γ]) :=
    finiteVolumeBBFSiteField Γ (G.flavorTwist D) (finiteVolumeBBFGridField Γ G.grid)
      l.1.1 l.1.2 l.2
  let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (H.active k))
  have hEslow (Y : Algebra G.modes) :
      E (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow k)) Y) = E Y := by
    change (ExteriorAlgebra.map (G.projection D k)).comp
      (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow k))) Y = _
    rw [ExteriorAlgebra.map_comp_map, physicalT3_projection_comp_slow G A k]
    rfl
  have hEE (Y : Algebra G.modes) : E (E Y) = E Y := by
    change (E.comp E) Y = E Y
    rw [ExteriorAlgebra.map_comp_map, finiteVolumeActiveModeProjection_comp _ _ subset_rfl]
  have hbulk := F.bulk_eq_periodizedRows k V hκ hρ hs hV
  have hdecode := (V.periodizedChart_norm_le Γ τc hτc κ ρ s hκ hρ hs hV).1
  have hsource := F.periodizedSource_eq_absoluteWords k δ hodd
  have hX : E (physicalT3HybridPreparedTwoSlot G A k V δ) =
      E (finiteVolumeBBFGridChartPolynomial Γ D.shell.p (finiteVolumeBBFFlavorTwist D.shell.p θ)
        G.grid κ ρ s U + hmsosSampledShell_absoluteWordPolynomial Γ wave
          (physicalT3SourceWordRow G A δ)) := by
    change E (E (F.bulk k V + F.periodizedSource k δ)) = _
    rw [hEE, map_add, hbulk, hsource, hEslow, hEslow, map_add]
    congr 2
    unfold finiteVolumeBBFGridChartPolynomial
    rw [hUdef, hdecode]
    rfl
  have h := hmsosSampledShell_gridVacuumRow_eq_ordinaryLog_of_activeInput Γ D.shell.p θ hθ
    G.grid site H k r (physicalT3HybridPreparedTwoSlot G A k V δ) hnest hcov rfl κ ρ s hρ hs
    U hU (physicalT3SourceWordRow G A δ) hX
  rw [hdiag] at h
  exact h.symm

/-- Readout bridge, centered form: the centered connected vacuum coefficient
of torus shell `k` at order `r + 1` of the two-slot input is the difference of
the split grid vacuum rows of the site-word rows of `δ` and `δ₀`. -/
theorem physicalT3PreparedVacuumOrder_twoSlot_sub_eq_gridVacuumRow_sub
    (k r : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (V : JetKernel (physicalNativeShellChart A).shell.p)
    (hV : V.FiniteAt κ ρ (infraredScale (physicalNativeShellChart A).shell k))
    (δ δ₀ : Raw) (hodd : ∀ i (a : Fin (2 * i + 3) → JetLeg) x, δ (2 * i + 3) a x = 0)
    (hodd₀ : ∀ i (a : Fin (2 * i + 3) → JetLeg) x, δ₀ (2 * i + 3) a x = 0)
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let D := physicalNativeShellChart A
    let row := hmsosSampledShell_gridVacuumRow (torusFirstStepModePeriodLattice T)
      (G.flavorTwist D) G.grid site (physicalT3HybridSampledShells G A u) k κ ρ
      (infraredScale D.shell k) (G.periodize D hκ hρ k V hV)
    physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedTwoSlot G A k V δ) k (r + 1) -
        physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedTwoSlot G A k V δ₀) k
          (r + 1) =
      row (physicalT3SourceWordRow G A δ) r - row (physicalT3SourceWordRow G A δ₀) r := by
  intro D row
  rw [physicalT3PreparedVacuumOrder_twoSlot_eq_gridVacuumRow G A u k r hκ hρ V hV δ hodd site,
    physicalT3PreparedVacuumOrder_twoSlot_eq_gridVacuumRow G A u k r hκ hρ V hV δ₀ hodd₀ site]

/-- The site-word row of the zero raw kernel vanishes. -/
theorem physicalT3SourceWordRow_zero :
    physicalT3SourceWordRow G A (fun _ _ _ => 0) = 0 := by
  funext w
  simp [physicalT3SourceWordRow, GridModes.sourceWordRow, finiteVolumeRelativePeriodization]

end

end TiltedIsing.Impl.RG.Packet3

