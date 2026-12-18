-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePeriodizedOrder
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedComparison
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellActiveReadout
import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # The finite degree readout of the periodized marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Each nonlinear order of the physical periodized-input shell derivative
is a sum of even-degree blocks with one marked slot (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_barePeriodizedLogOrder_hasDerivAt_degreeBlocks
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced out Y)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s rB rW : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin 2 → ℝ × ℝ → ℂ) (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Y
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C R (W + t • Q) (r + 2))
      (((r + 2).factorial : ℂ)⁻¹ •
        ∑ root : Fin (r + 2), ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
          let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
          @ite (Algebra d) (0 < l.val ∧ (∀ i, Even (degrees i + 2))) (Classical.propDecidable _)
            (witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root (Fin.last (r + 1))
              τ g κ ρ s U 0 (R ∘ v)) 0) 0 := by
  intro Γ τ C Q W v
  have h := witnessEndpoint_barePeriodizedLogOrder_hasDerivAt_grouped
    (r := r) y out grid Y hY p κ ρ s rB rW hρ hs g R U hU
  dsimp only at h
  refine h.congr_deriv (congrArg (fun A : Algebra d => (((r + 2).factorial : ℂ)⁻¹) • A) ?_)
  refine Finset.sum_congr rfl fun root _ => ?_
  refine Eq.trans ?_ (witnessEndpoint_barePeriodizedGrouped_eq_filteredDegreeBlocks
    y rB rW out Y root τ κ ρ s hρ hs U hU g (R ∘ v))
  unfold witnessEndpointBareMixedGrouped
  dsimp only
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  apply congrArg (fun a : ℂ => a • _)
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hle' : root.succAbove j ≤ root.succAbove (Fin.last r) :=
    (Fin.succAboveOrderEmb root).monotone (Fin.le_last j)
  have hu : (if root.succAbove j = root.succAbove (Fin.last r) then U - 0
      else if (root.succAbove j).val < (root.succAbove (Fin.last r)).val then U else 0) = U := by
    split_ifs with he hlt
    · exact sub_zero U
    · rfl
    · have hlt' : root.succAbove j < root.succAbove (Fin.last r) := lt_of_le_of_ne hle' he
      exact (hlt hlt').elim
  rw [hu]

set_option backward.isDefEq.respectTransparency false in
/-- The linear shell order contracts the marked polynomial alone. In
particular the same contribution occurs for the compensated and
periodized bulk charts, even for a singular covariance. -/
theorem witnessEndpoint_bareLogOrderOne_hasDerivAt
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V Q : Algebra d) :
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C R (V + t • Q) 1)
      (externalCovarianceFunctional C
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod R) Q)) 0 := by
  have h := witnessEndpoint_shellGridLogOrder_hasDerivAt C R V Q 0
  dsimp only at h
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h
  refine h.congr_deriv ?_
  change (∑ j : Fin 1, gaussianCovarianceJointCumulant C
    (fun i : Fin 1 => ExteriorAlgebra.map (LinearMap.id.prod R)
      (Function.update (fun _ => V) j Q i))) = _
  simp only [Fin.sum_univ_one, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    Function.update_self, externalCovarianceFunctional_doubled]

set_option backward.isDefEq.respectTransparency false in
/-- Projecting the actual grid logarithm onto the active fields commutes
with taking each ordinary Taylor coefficient. This uses the same
projection as the marked degree expansion, at every order. -/
theorem witnessEndpoint_bareGridLogCoefficient_map
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V : Algebra d) (r : ℕ) :
    ExteriorAlgebra.map R (finiteVolumeBBFGridLogCoefficient C LinearMap.id V r) =
      finiteVolumeBBFGridLogCoefficient C R V r := by
  unfold finiteVolumeBBFGridLogCoefficient
  rw [referenceLatticeUV_firstSourceOrdinaryLogCoefficient_map_algHom]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change ExteriorAlgebra.map R (((n.factorial : ℂ)⁻¹) • _) = _
  rw [map_smul]
  congr 1
  have hsub (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P =
        LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d) +
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d)).comp P := by
    apply LinearMap.ext
    intro x
    simp
  simp only [hsub]
  change ExteriorAlgebra.map R (externalCovarianceFunctional C
      (referenceUV_externalSubstitution LinearMap.id (V ^ n))) =
    externalCovarianceFunctional C (referenceUV_externalSubstitution R (V ^ n))
  rw [referenceLatticeUV_externalSubstitution_eq_map_id R,
    referenceLatticeUV_externalCovarianceFunctional_map_prodMap]

set_option backward.isDefEq.respectTransparency false in
/-- The physical one-vertex derivative is common to both inputs of the
bare-shell comparison. There is no ordinary vertex at which to insert a
chart discrepancy in this order (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareLogOrderOne_sub_deriv_eq_zero
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V W Q : Algebra d) :
    let f (t : ℂ) : Algebra d := ExteriorAlgebra.map R
      (finiteVolumeBBFGridLogCoefficient C LinearMap.id (V + t • Q) 1 -
        finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) 1)
    deriv f 0 = 0 := by
  dsimp only
  simp_rw [map_sub, witnessEndpoint_bareGridLogCoefficient_map]
  have h := (witnessEndpoint_bareLogOrderOne_hasDerivAt C R V Q).sub
    (witnessEndpoint_bareLogOrderOne_hasDerivAt C R W Q)
  exact h.deriv.trans (sub_self _)

set_option backward.isDefEq.respectTransparency false in
/-- Read the nonconstant part of the physical periodized shell derivative
on the projected fields. The finite degree window, marked placements
and factorial are those of the signed winding comparison (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_barePeriodizedLogOrder_projectedReadout
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced out Y)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s rB rW : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin 2 → ℝ × ℝ → ℂ) (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) (read : Algebra d →ₗ[ℂ] ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Y
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let P := deriv (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) (r + 2)) 0
    read (ExteriorAlgebra.map R (P - grassmannScalarPart d P • 1)) =
      ((r + 2).factorial : ℂ)⁻¹ *
        ∑ root : Fin (r + 2), ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
          let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
          if 0 < l.val ∧ (∀ i, Even (degrees i + 2)) then
            let A := witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root
              (Fin.last (r + 1)) τ g κ ρ s U 0 (R ∘ v)
            read (A - grassmannScalarPart d A • 1)
          else 0 := by
  intro Γ τ C Q W v P
  let F : Algebra d →ₗ[ℂ] ℂ :=
    read.comp ((ExteriorAlgebra.map R).toLinearMap.comp
      (LinearMap.id - (grassmannScalarPart d).smulRight (1 : Algebra d)))
  change F P = _
  have h := (witnessEndpoint_barePeriodizedLogOrder_hasDerivAt_degreeBlocks
    (r := r) y out grid Y hY p κ ρ s rB rW hρ hs g LinearMap.id U hU).deriv
  simp only [LinearMap.id_coe, Function.id_comp] at h
  change P = _ at h
  rw [h, map_smul, smul_eq_mul]
  congr 1
  simp only [map_sum]
  refine Finset.sum_congr rfl fun root _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · exact congrArg read (witnessEndpoint_bareMixedDegreeBlock_project_nonconstant
      y rB rW out Y _ root (Fin.last (r + 1)) τ g κ ρ s U 0 v R)
  · exact map_zero F

set_option backward.isDefEq.respectTransparency false in
/-- Compare the actual periodized-input nonlinear derivative directly
with the active planar lift. Each summand on the right is the scaled
readout used by the signed winding estimate (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_barePeriodizedLogOrder_sub_lift_readout
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced out Y)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin 2 → ℝ × ℝ → ℂ) (active : Finset (Fin d))
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) (read : Algebra d →ₗ[ℂ] ℂ)
    (x₀ : HexCoord) (bulk : JetKernel p)
    (marked : (root : Fin (r + 2)) → (a : JetKernelOneStepColorDatum (r + 2)) →
      (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let rW := Real.sqrt cut.cutoff.d.1
    let rB := 1 / rW
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Y
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let R := finiteVolumeActiveModeProjection active
    let P := deriv (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C LinearMap.id (W + t • Q) (r + 2)) 0
    let lift (root : Fin (r + 2)) (degrees : Fin (r + 2) → ℕ) :=
      witnessEndpointBareShellActiveLift degrees root θ ρ s cGram x₀ (fun _ => bulk)
        (marked root) G active v
    let block (root : Fin (r + 2)) (degrees : Fin (r + 2) → ℕ) :=
      witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root (Fin.last (r + 1))
        τ g κ ρ s U 0 v
    read (ExteriorAlgebra.map R (P - grassmannScalarPart d P • 1)) -
      ((r + 2).factorial : ℂ)⁻¹ *
        (∑ root : Fin (r + 2), ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
          let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
          if 0 < l.val ∧ (∀ i, Even (degrees i + 2)) then read (lift root degrees) else 0) =
      ((r + 2).factorial : ℂ)⁻¹ *
        ∑ root : Fin (r + 2), ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
          let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
          if 0 < l.val ∧ (∀ i, Even (degrees i + 2)) then
            let B := block root degrees
            read (ExteriorAlgebra.map R (B - grassmannScalarPart d B • 1) - lift root degrees)
          else 0 := by
  intro Γ θ τ rW rB C Q W v R P lift block
  have hproj := witnessEndpoint_barePeriodizedLogOrder_projectedReadout
    (r := r) y out grid Y hY p κ ρ s rB rW hρ hs g R U hU read
  dsimp only at hproj
  rw [hproj, ← mul_sub]
  congr 1
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun root _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · have h := witnessEndpoint_bareMixedDegreeBlock_project_nonconstant y rB rW out Y
      (root.insertNth (l.val - 1) (fun j => (f j).val)) root (Fin.last (r + 1)) τ g κ ρ s U 0 v R
    dsimp only at h
    rw [← h, read.map_sub]
  · exact sub_zero 0

set_option backward.isDefEq.respectTransparency false in
private theorem bareLogOrder_projection_sub_deriv
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (R : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V W Q : Algebra d) (r : ℕ) :
    let F (A : Algebra d) (t : ℂ) := finiteVolumeBBFGridLogCoefficient C LinearMap.id (A + t • Q) (r + 1)
    deriv (fun t : ℂ => ExteriorAlgebra.map R (F V t - F W t)) 0 =
      ExteriorAlgebra.map R (deriv (F V) 0 - deriv (F W) 0) := by
  intro F
  let L : Algebra d →L[ℂ] Algebra d := (ExteriorAlgebra.map R).toLinearMap.toContinuousLinearMap
  have hV := witnessEndpoint_shellGridLogOrder_hasDerivAt C LinearMap.id V Q r
  have hW := witnessEndpoint_shellGridLogOrder_hasDerivAt C LinearMap.id W Q r
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (hV.sub hW)
  change deriv (fun t => L (F V t - F W t)) 0 = L (deriv (F V) 0 - deriv (F W) 0)
  exact h.deriv.trans (congrArg L (congrArg₂ (· - ·) hV.deriv.symm hW.deriv.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The compensated marked readout differs from the corresponding planar
lift by the sum of the chart discrepancy and the signed winding correction.
Both errors use the physical incoming marked polynomial on the same active
fields (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareCompensatedLogOrder_sub_lift_readout
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k) (hY : SpatialKernelColourBalanced out Y)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (g : Fin 2 → ℝ × ℝ → ℂ) (active : Finset (Fin d))
    (V : Algebra d) (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) (read : Algebra d →ₗ[ℂ] ℂ)
    (x₀ : HexCoord) (bulk : JetKernel p)
    (marked : (root : Fin (r + 2)) → (a : JetKernelOneStepColorDatum (r + 2)) →
      (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let rW := Real.sqrt cut.cutoff.d.1
    let rB := 1 / rW
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Q := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Y
    let W := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let v (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let R := finiteVolumeActiveModeProjection active
    let F (A : Algebra d) (t : ℂ) := finiteVolumeBBFGridLogCoefficient C LinearMap.id (A + t • Q) (r + 2)
    let P := deriv (F V) 0
    let E := deriv (fun t => ExteriorAlgebra.map R (F V t - F W t)) 0
    let lift (root : Fin (r + 2)) (degrees : Fin (r + 2) → ℕ) :=
      witnessEndpointBareShellActiveLift degrees root θ ρ s cGram x₀ (fun _ => bulk)
        (marked root) G active v
    let block (root : Fin (r + 2)) (degrees : Fin (r + 2) → ℕ) :=
      witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root (Fin.last (r + 1))
        τ g κ ρ s U 0 v
    read (ExteriorAlgebra.map R (P - grassmannScalarPart d P • 1)) -
      ((r + 2).factorial : ℂ)⁻¹ *
        (∑ root : Fin (r + 2), ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
          let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
          if 0 < l.val ∧ (∀ i, Even (degrees i + 2)) then read (lift root degrees) else 0) =
      read (E - grassmannScalarPart d E • 1) + ((r + 2).factorial : ℂ)⁻¹ *
        ∑ root : Fin (r + 2), ∑ l : Fin (2 * k), ∑ f : Fin (r + 1) → Fin (2 * d),
          let degrees : Fin (r + 2) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
          if 0 < l.val ∧ (∀ i, Even (degrees i + 2)) then
            let B := block root degrees
            read (ExteriorAlgebra.map R (B - grassmannScalarPart d B • 1) - lift root degrees)
          else 0 := by
  intro Γ θ τ rW rB C Q W v R F P E lift block
  have hE : E = ExteriorAlgebra.map R (P - deriv (F W) 0) :=
    bareLogOrder_projection_sub_deriv C R V W Q (r + 1)
  have hperiodized := witnessEndpoint_barePeriodizedLogOrder_sub_lift_readout
    (r := r) y cut out grid Y hY p κ ρ s cGram hρ hs g active U hU read x₀ bulk marked G
  dsimp only at hperiodized
  have hnonconstant (A : Algebra d) :
      ExteriorAlgebra.map R A - grassmannScalarPart d (ExteriorAlgebra.map R A) • 1 =
        ExteriorAlgebra.map R (A - grassmannScalarPart d A • 1) := by
    rw [map_sub, map_smul, map_one, grassmannScalarPart_exteriorMap]
  rw [hE, ← hperiodized, hnonconstant]
  let L : Algebra d →ₗ[ℂ] ℂ :=
    read.comp ((ExteriorAlgebra.map R).toLinearMap.comp
      (LinearMap.id - (grassmannScalarPart d).smulRight (1 : Algebra d)))
  change L P - _ = L (P - deriv (F W) 0) + (L (deriv (F W) 0) - _)
  rw [map_sub]
  ring

end TiltedIsing.Impl.Transfer
