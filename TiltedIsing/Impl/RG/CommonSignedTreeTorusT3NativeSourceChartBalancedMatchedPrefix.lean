-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingPhysicalShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingPhysicalShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalGramResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledInductionReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedWideDivisor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingBalancedSuccessor

/-! # Charge balance of the stopped physical receiving charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped InnerProductSpace

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

private theorem receivingSuccessor_of_centeredReadout_of_balance
    {B : JetKernel A.shell.p} (matched : PhysicalT3ReferenceHistory A B u)
    (UV₀ UV₁ : Algebra G.modes) (hUV₀ : GrassmannEven UV₀) (hUV₁ : GrassmannEven UV₁) (k : ℕ)
    (κ ρ H I lo c₁ cΓ a K Cp : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hShape : rgTorusShapeNorm T ≤ H) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let g₀ := PhysicalT2BulkHistory.shells A B k
    let Λ := max (c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    ‖jetAdaptedMomentumInverse D‖ ≤ I → lo ≤ (T.scale : ℝ) * s →
    SourceRGShellBounds D k K c₁ cΓ g₀ →
    (∀ (l r : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D g₀).value (l, x) (r, 0)‖ *
        jetKernelOneStepLineWeight K s x ≤ Cp * s ^ (1 + (l.2.order + r.2.order))) →
    ((5 / 4 : ℝ) * (1 / Real.sqrt 2) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) →
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV k
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let P UV := physicalT3HybridPreparedOf G A u k (Y UV)
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    (∀ n α x, ¬ InfraredBalancedLabels (fun i => (α i).1) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n α x = 0) →
    let wave l x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s U
    let project j := ExteriorAlgebra.map (G.projection D j)
    project k (P UV₁ - P UV₀) =
      project k (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    project k (P UV₀) = project k bulk →
    Λ * (‖U‖ + s ^ 2 * ‖V‖) ≤ 1 →
    let h : ConditionalRenormalizedTreesHistoryCoordinates k :=
      match k with
      | 0 => fun _ => (((u 0).1 0).1, 0)
      | j + 1 => (u (j + 1)).1
    let g := criticalComplexShells D (physicalShellRatio h) false k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let order (z : ℂ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ (2 * G.modes) τ e κ ρ s cg hρ hs z J
          (fun i => if a i then .sourced m e V else .bulk U)
    let z := 1 + KernelChart.z (u (k + 1)).1
    z ≠ 0 → 1 / Real.sqrt (2 * ‖z‖) + 4 * (Real.sqrt cg / ρ) ≤ 1 →
    ∀ (plane : SourcedJetChart Γ) (error : ℝ), ‖(∑' r, order z r) - plane‖ ≤ error →
    let receive := sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs)
    ∀ nextPlane : SourcedJetChart Γ,
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (receive plane) =
      sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (k + 1)) nextPlane →
    ∃ chart : SourcedJetChart Γ,
    ‖chart - nextPlane‖ ≤ error ∧
    (∀ n α x, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (k + 1)) chart n α x = 0) ∧
    (∀ n α x, ¬ InfraredBalancedLabels (fun i => (α i).1) →
      sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (k + 1)) chart n α x = 0) ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₀ (k + 1)) ≠ 0 ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₁ (k + 1)) ≠ 0 ∧
    project (k + 1) (physicalT3NativeRegularPrepared G A u UV₁ (k + 1) -
        physicalT3NativeRegularPrepared G A u UV₀ (k + 1)) =
      project (k + 1) (sourcedJetChartPolynomial Γ e κ ρ (infraredScale D.shell (k + 1))
        (2 * G.modes) wave chart) := by
  intro Γ D τ s cg g₀ Λ hInv hStop hShell hPoint hReserve
    hs Y hScalar₀ hScalar₁ P e U V hU hEven hBalance wave bulk project hCentered hP₀
    hMass h g J order z hz hzReserve plane error hError receive nextPlane hDecode
  have hP₁ : project k (P UV₁) =
      project k (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) := by
    rw [map_sub, hP₀] at hCentered
    rw [map_add, add_comm, ← hCentered, sub_add_cancel]
  obtain ⟨hDistance, hOdd, hNZ₀, hNZ₁, hEq⟩ :=
    physicalT3RegularMoment_receivingChart_of_physicalShellReserve G A u matched UV₀ UV₁
      hUV₀ hUV₁ k κ ρ H I lo c₁ cΓ a K Cp hκ hρ hH hI hlo hc₁ hcΓ ha hCp hK hShape site
      hInv hStop hShell hPoint hReserve hScalar₀ hScalar₁ e U V hU hEven hP₁ hP₀ hMass
      hz hzReserve plane error hError
  have hs' : infraredScale D.shell (k + 1) = s / 2 := infraredScale_succ D.shell k
  rw [hs'] at hDecode
  have hNext := sourcedJetChartDecode_injective Γ e 2 κ ρ (s / 2) hρ (half_pos hs) hDecode
  refine ⟨receive (∑' r, order z r), ?_, ?_, ?_, hNZ₀, hNZ₁, hEq⟩
  · rw [← hNext]
    exact hDistance
  · rw [hs']
    exact hOdd
  · rw [hs']
    intro n α x hα
    by_cases hSummable : Summable (order z)
    · have hWeighted (i : ℕ) (a : Fin (i + 2) → JetLeg)
          (ha : ¬ InfraredBalancedLabels (fun j => (a j).1))
          (y : Fin (i + 2) → (ℤ × ℤ) ⧸ Γ) : V ⟨i, a, y⟩ = 0 := by
        have h := hBalance i a y ha
        rw [sourcedJetChartDecode] at h
        exact (div_eq_zero_iff.mp h).resolve_right
          (Complex.ofReal_ne_zero.mpr (sourcedJetChartWeight_pos Γ e 2 κ ρ s hρ hs _).ne')
      exact sourcedBBFGridReceiving_alternating_decode_unbalanced Γ (2 * G.modes)
        τ e κ ρ s cg hκ hρ hs z g U V hU hWeighted hSummable n α x hα
    · rw [tsum_eq_zero_of_not_summable hSummable]
      simp only [receive, sourcedJetChartAlternating_decode, jetKernelOneStepAlternating]
      simp [sourcedJetChartDecode]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Grassmann Packet3 Transfer Weak51
open scoped InnerProductSpace

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

private theorem receiving_hybridPrepared_eq_native
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (C : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart C false) j)
    (UV : Algebra G.modes) (k : ℕ) :
    physicalT3HybridPreparedOf G C u k (physicalT3RegularMoment G C u UV k) =
      physicalT3NativeRegularPrepared G C u UV k := by
  cases k with
  | zero =>
    simp only [physicalT3HybridPreparedOf, physicalT3HybridFieldScale, physicalT3HybridKinetic,
      physicalT3NativeRegularPrepared, ite_true]
    rw [show bilinearForm G.modes 0 = 0 by simp [bilinearForm], add_zero]
    have hId : diracScalarGeneratorMap (n := G.modes) 1 id id = LinearMap.id := by
      rw [diracScalarGeneratorMap, one_smul]
      apply (Pi.basisFun ℂ (Fin (2 * G.modes))).ext
      intro i
      rw [gaussianGeneratorMap, Module.Basis.constr_basis]
      by_cases hi : i.val < G.modes
      · simp only [hi, dite_true, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
        rfl
      · simp only [hi, dite_false, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
        have he : (⟨G.modes + (i.val - G.modes), by omega⟩ : Fin (2 * G.modes)) = i := by
          apply Fin.ext
          change G.modes + (i.val - G.modes) = i.val
          omega
        simp only [whiteVector, he]
    rw [hId, ExteriorAlgebra.map_id, AlgHom.id_apply]
  | succ j => exact physicalT3HybridPreparedOf_succ_eq_nativePrepared G C u UV j

/-- Receive the comparison of the actual connected-order sum on the
literal matched history. The two scalar guards and the next projected
preparation are returned on the same chart. -/
private theorem nativeState_receivingComparison_of_connectedOrders_of_balance
    (T : Packet8NativeTrajectoryAt hb hx w d) (hMatched : T.IsMatched)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (UV₀ UV₁ : Algebra G.modes) (hEven₀ : GrassmannEven UV₀) (hEven₁ : GrassmannEven UV₁)
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    (j : ℕ) (κ ρ H I lo c₁ cΓ a K Cp : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hShape : rgTorusShapeNorm S ≤ H) :
    let Γ := torusFirstStepModePeriodLattice S
    let D := T.native
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let C := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state C T.compensated
    let τ := G.flavorTwist D
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let g := T.shells j
    let ζ := T.prescription.normalization j
    let Λ := c₁ / cg
    let P := (Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha)
    let L := max Λ P
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    ‖jetAdaptedMomentumInverse D‖ ≤ I → lo ≤ (S.scale : ℝ) * s →
    SourceRGShellBounds D j K c₁ cΓ g →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
    ((5 / 4 : ℝ) * (1 / Real.sqrt 2) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) →
    ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1 →
    ∀ {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ) (b : FiniteVolumeJetChart Γ)
      (v next : SourcedJetChart Γ) (plane : ℕ → SourcedJetChart Γ) (error : ℝ),
    L * (‖b‖ + s ^ 2 * ‖v‖) ≤ 1 →
    let order (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ (2 * G.modes) τ e κ ρ s cg hρ hs ζ J
        (fun i => if a i then .sourced m e v else .bulk b)
    ‖(∑' r, order r) - ∑' r, plane r‖ ≤ error →
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs) (∑' r, plane r)) =
      sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (j + 1)) next →
    let proj k := ExteriorAlgebra.map (G.projection D k)
    let wave l z := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s b
    WitnessGridChartBalanced b →
    proj j (physicalT3NativeRegularPrepared G C u UV₀ j) = proj j bulk →
    grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₀ j) ≠ 0 →
    grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₁ j) ≠ 0 →
    (∀ k α z, ¬Even (k + 2) → sourcedJetChartDecode Γ e 2 κ ρ s v k α z = 0) →
    (∀ k α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
      sourcedJetChartDecode Γ e 2 κ ρ s v k α z = 0) →
    proj j (physicalT3NativeRegularPrepared G C u UV₁ j - physicalT3NativeRegularPrepared G C u UV₀ j) =
      proj j (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave v) →
    ∃ chart : SourcedJetChart Γ,
      ‖chart - next‖ ≤ error ∧
      (∀ k α z, ¬Even (k + 2) →
        sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (j + 1)) chart k α z = 0) ∧
      (∀ k α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
        sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (j + 1)) chart k α z = 0) ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₀ (j + 1)) ≠ 0 ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₁ (j + 1)) ≠ 0 ∧
      proj (j + 1) (physicalT3NativeRegularPrepared G C u UV₁ (j + 1) -
        physicalT3NativeRegularPrepared G C u UV₀ (j + 1)) =
        proj (j + 1) (sourcedJetChartPolynomial Γ e κ ρ (infraredScale D.shell (j + 1))
          (2 * G.modes) wave chart) := by
  intro Γ D s hs C u τ cg g ζ Λ P L J hInv hStop hShell hPoint hUnit hNZ hReserve
    m e b v next plane error hSmall order hError hDecode proj wave bulk hBal hRead hNZ₀ hNZ₁
    hOdd hBalance hCentered
  have hg : PhysicalT2BulkHistory.shells C T.compensated j = g := T.nativeShells_eq_shells hMatched j
  have hz : (1 : ℂ) + KernelChart.z (u (j + 1)).1 = ζ := T.nativeState_divisor_eq_prescription hMatched j
  have hShell' : SourceRGShellBounds D j K c₁ cΓ (PhysicalT2BulkHistory.shells C T.compensated j) := by
    rwa [hg]
  have hPoint' (l m : JetLeg) (z : ℤ × ℤ) :
      ‖(sourceRGShellPairing D (PhysicalT2BulkHistory.shells C T.compensated j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order)) := by
    rw [hg]
    exact hPoint l m z
  have hNZ' : (1 : ℂ) + KernelChart.z (u (j + 1)).1 ≠ 0 := hz ▸ hNZ
  have hRes' : 1 / Real.sqrt (2 * ‖(1 : ℂ) + KernelChart.z (u (j + 1)).1‖) +
      4 * (Real.sqrt cg / ρ) ≤ 1 := by rwa [hz]
  have hPrep := receiving_hybridPrepared_eq_native G C u
  have hCentered' := hCentered
  rw [← hPrep UV₁ j, ← hPrep UV₀ j] at hCentered'
  have hRead' := hRead
  rw [← hPrep UV₀ j] at hRead'
  refine Packet3.receivingSuccessor_of_centeredReadout_of_balance G C u T.nativeState_referenceHistory
    UV₀ UV₁ hEven₀ hEven₁ j κ ρ H I lo c₁ cΓ a K Cp hκ hρ hH hI hlo hc₁ hcΓ ha hCp hK
    hShape site hInv hStop hShell' hPoint' hUnit hNZ₀ hNZ₁ e b v hBal hOdd hBalance hCentered' hRead'
    hSmall hNZ' hRes' (∑' r, plane r) error ?_ next hDecode
  let h (k : ℕ) : ConditionalRenormalizedTreesHistoryCoordinates k :=
    match k with
    | 0 => fun _ => (((u 0).1 0).1, 0)
    | l + 1 => (u (l + 1)).1
  let shell (k : ℕ) := criticalComplexShells (physicalNativeShellChart C) (physicalShellRatio (h k)) false k
  have hShellEq (k : ℕ) : shell k = PhysicalT2BulkHistory.shells C T.compensated k := by
    cases k <;> rfl
  have hActual : shell j = g := (hShellEq j).trans hg
  let orders (g' : Fin 2 → ℝ × ℝ → ℂ) (z' : ℂ) (r : ℕ) :=
    ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ (2 * G.modes) τ e κ ρ s cg hρ hs z'
        (finiteVolumeJetBBFUnitPairing Γ τ g' s (cg * s))
        (fun i => if a i then .sourced m e v else .bulk b)
  change ‖(∑' r, orders (shell j) (1 + KernelChart.z (u (j + 1)).1) r) - ∑' r, plane r‖ ≤ error
  rw [hActual, hz]
  exact hError

private theorem nativeState_scaledReceivingComparison_of_planarOrders_of_balance
    (T : Packet8NativeTrajectoryAt hb hx w d) (hMatched : T.IsMatched)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (UV₀ UV₁ : Algebra G.modes) (hEven₀ : GrassmannEven UV₀) (hEven₁ : GrassmannEven UV₁)
    {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
    (j : ℕ) (κ ρ H I lo c₁ cΓ a K Cp : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hShape : rgTorusShapeNorm S ≤ H)
    {c cBulk cPlane E A M mass : ℝ} (hc : 0 ≤ c) (hcBulk : c ≤ cBulk) (hcPlane : c ≤ cPlane)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hM : 0 ≤ M) (hMass₀ : 0 ≤ mass)
    (hMass : mass ≤ (7 / 3 : ℝ) ^ j * M) :
    let Γ := torusFirstStepModePeriodLattice S
    let D := T.native
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let C := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state C T.compensated
    let τ := G.flavorTwist D
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let g := T.shells j
    let ζ := T.prescription.normalization j
    let Λ := c₁ / cg
    let P := (Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha)
    let L := max Λ P
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    ‖jetAdaptedMomentumInverse D‖ ≤ I → lo ≤ (S.scale : ℝ) * s →
    SourceRGShellBounds D j K c₁ cΓ g →
    (∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + m.2.order))) →
    ((5 / 4 : ℝ) * (1 / Real.sqrt 2) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) →
    ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cg / ρ) ≤ 1 →
    ∀ {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ Γ) (b bPlane bWide : FiniteVolumeJetChart Γ)
      (v vPlane vWide next : SourcedJetChart Γ) (κWide : ℝ) (plane : ℕ → SourcedJetChart Γ),
    L * max ‖b‖ ‖bPlane‖ + L * s ^ 2 * max ‖v‖ ‖vPlane‖ ≤ 1 →
    ‖b - bPlane‖ ≤ E * Real.exp (-cBulk * Real.sqrt ((S.scale : ℝ) * s)) →
    ‖vPlane‖ ≤ mass →
    finiteVolumeJetChartDecode Γ κ ρ s bPlane = finiteVolumeJetChartDecode Γ κWide ρ s bWide →
    sourcedJetChartDecode Γ e 2 κ ρ s vPlane = sourcedJetChartDecode Γ e 2 κWide ρ s vWide →
    let reserved (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      ∑ dg : Fin (r + 1) → Fin (2 * G.modes),
        sourcedBBFReservedColorChartSum Γ τ e κ κWide ρ s cg hρ hs ζ J
          (fun i => (dg i).val) (fun i => if a i then .sourced m e vWide else .bulk bWide)
    Summable (fun r => ‖reserved r‖) → Summable (fun r => ‖plane r‖) →
    ‖(∑' r, reserved r) - ∑' r, plane r‖ ≤
      A * Real.exp (-cPlane * Real.sqrt ((S.scale : ℝ) * s)) * mass →
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs) (∑' r, plane r)) =
      sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (j + 1)) next →
    let proj k := ExteriorAlgebra.map (G.projection D k)
    let wave l z := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s b
    WitnessGridChartBalanced b →
    proj j (physicalT3NativeRegularPrepared G C u UV₀ j) = proj j bulk →
    grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₀ j) ≠ 0 →
    grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₁ j) ≠ 0 →
    (∀ k α z, ¬Even (k + 2) → sourcedJetChartDecode Γ e 2 κ ρ s v k α z = 0) →
    (∀ k α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
      sourcedJetChartDecode Γ e 2 κ ρ s v k α z = 0) →
    proj j (physicalT3NativeRegularPrepared G C u UV₁ j - physicalT3NativeRegularPrepared G C u UV₀ j) =
      proj j (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave v) →
    ∃ chart : SourcedJetChart Γ,
      ‖chart - next‖ ≤ 8 * ‖v - vPlane‖ + (7 / 3 : ℝ) ^ (j + 1) *
        (((2 * Λ * E + A) * M) *
          Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale D.shell (j + 1)))) ∧
      (∀ k α z, ¬Even (k + 2) →
        sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (j + 1)) chart k α z = 0) ∧
      (∀ k α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
        sourcedJetChartDecode Γ e 2 κ ρ (infraredScale D.shell (j + 1)) chart k α z = 0) ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₀ (j + 1)) ≠ 0 ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G C u UV₁ (j + 1)) ≠ 0 ∧
      proj (j + 1) (physicalT3NativeRegularPrepared G C u UV₁ (j + 1) -
        physicalT3NativeRegularPrepared G C u UV₀ (j + 1)) =
        proj (j + 1) (sourcedJetChartPolynomial Γ e κ ρ (infraredScale D.shell (j + 1))
          (2 * G.modes) wave chart) := by
  intro Γ D s hs C u τ cg g ζ Λ P L J hInv hStop hShell hPoint hUnit hNZ hReserve
    m e b bPlane bWide v vPlane vWide next κWide plane hSmall hBulk hV hBD hVD
    reserved hReserved hPlane hDefect hDecode proj wave bulk hBal hRead hNZ₀ hNZ₁ hOdd hBalance hCentered
  obtain ⟨_, _, hcg, _, _, rfl, rfl, _⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ (zero_lt_one.trans_le hH) hI hlo hc₁ hcΓ
  have hτ : ∀ w x, ‖τ w x‖ = 1 := by
    exact finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p (physicalTorusBoundary G)
      (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  have hL : 0 ≤ L := (div_nonneg hc₁.le hcg.le).trans (le_max_left _ _)
  have hResponseSmall : Λ * max ‖b‖ ‖bPlane‖ + s ^ 2 * P * max ‖v‖ ‖vPlane‖ ≤ 1 := by
    apply le_trans _ hSmall
    rw [mul_comm L (s ^ 2)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_trans (norm_nonneg b) (le_max_left _ _)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg s))
        (le_trans (norm_nonneg v) (le_max_left _ _)))
  have hIncoming : L * (‖b‖ + s ^ 2 * ‖v‖) ≤ 1 := by
    rw [mul_add, ← mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hL)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hL (sq_nonneg _)))).trans hSmall
  obtain ⟨_, hError⟩ :=
    sourcedBBFGridOrderChart_physicalScaledComparison_of_bounds_of_physicalGram
      S D j (2 * G.modes) hc₁ hcg hH hlo hI hcΓ hShape hInv hStop rfl ha hCp hK hκ hρ
      τ hτ g hShell hPoint ζ hNZ hReserve hc hcBulk hcPlane hE hA hM hMass₀ hMass
      e b bPlane bWide v vPlane vWide κWide plane hResponseSmall hBulk hV hBD hVD
      hReserved hPlane hDefect
  exact T.nativeState_receivingComparison_of_connectedOrders_of_balance hMatched G UV₀ UV₁ hEven₀ hEven₁
    site j κ ρ H I lo c₁ cΓ a K Cp hκ hρ hH hI hlo hc₁ hcΓ ha hCp hK hShape
    hInv hStop hShell hPoint hUnit hNZ hReserve e b v next plane _
    hIncoming hError hDecode hBal hRead hNZ₀ hNZ₁ hOdd hBalance hCentered

/-- The physical stopped charts preserve charge balance along the same readout and error induction. -/
theorem nativeState_balancedSourcedCharts_through_stop_of_scaledPlanarOrders
    (H I lo κ ρ c₁ cΓ a K Cp rate rate' : ℝ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hCp : 0 ≤ Cp)
    (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hRate' : 0 < rate') (hRates : rate' < rate) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let Λ := c₁ / cg
    let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    50 * Real.sqrt cg ≤ ρ →
    ∃ C ≥ 0,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
    ∀ {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S),
    rgTorusShapeNorm S ≤ H → ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (UV₀ UV₁ : Algebra G.modes), GrassmannEven UV₀ → GrassmannEven UV₁ →
    let Γ := torusFirstStepModePeriodLattice S
    let D := T.native
    let A := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state A T.compensated
    let τ := G.flavorTwist D
    let s := infraredScale D.shell
    let N : ℝ := S.scale
    ∀ {n m : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (e : Fin m → (ℤ × ℤ) ⧸ Γ)
      (J : ℕ) (κWide bulkCap bulkError planarError M B rateBulk ratePlane : ℝ)
      (Q Qplane Qwide : ℕ → FiniteVolumeJetChart Γ)
      (P Pwide : ℕ → SourcedJetChart Γ) (seed : SourcedJetChart Γ)
      (plane : ℕ → ℕ → SourcedJetChart Γ),
    0 ≤ bulkError → 0 ≤ planarError → 0 ≤ M → 0 ≤ B →
    rate ≤ rateBulk → rate ≤ ratePlane → (2 * Λ * bulkError + planarError) * M ≤ B →
    bulkCap + (L * s 0 ^ 2) * (M + B * C) ≤ 1 →
    let wave l z := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let project j := ExteriorAlgebra.map (G.projection D j)
    let aug UV j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j)
    let prep UV j := physicalT3NativeRegularPrepared G A u UV j
    let read j v := sourcedJetChartPolynomial Γ e κ ρ (s j) (2 * G.modes) wave v
    let Good j v :=
      aug UV₀ j ≠ 0 ∧ aug UV₁ j ≠ 0 ∧
      (∀ n α z, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ (s j) v n α z = 0) ∧
      (∀ n α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
        sourcedJetChartDecode Γ e 2 κ ρ (s j) v n α z = 0) ∧
      project j (prep UV₁ j - prep UV₀ j) = project j (read j v)
    let growth (j : ℕ) := (7 / 3 : ℝ) ^ j
    Good 0 seed → ‖seed - P 0‖ ≤ B * Real.exp (-rate * Real.sqrt (N * s 0)) →
    (∀ j ≤ J, lo ≤ N * s j ∧
      L * max ‖Q j‖ ‖Qplane j‖ ≤ bulkCap ∧ ‖P j‖ ≤ growth j * M) →
    (∀ j < J,
      SourceRGShellBounds D j K c₁ cΓ (T.shells j) ∧
      (∀ (l r : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
          jetKernelOneStepLineWeight K (s j) z ≤ Cp * s j ^ (1 + (l.2.order + r.2.order))) ∧
      WitnessGridChartBalanced (Q j) ∧ project j (prep UV₀ j) = project j (G.read D κ ρ j (Q j)) ∧
      ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-rateBulk * Real.sqrt (N * s j)) ∧
      finiteVolumeJetChartDecode Γ κ ρ (s j) (Qplane j) =
        finiteVolumeJetChartDecode Γ κWide ρ (s j) (Qwide j) ∧
      sourcedJetChartDecode Γ e 2 κ ρ (s j) (P j) =
        sourcedJetChartDecode Γ e 2 κWide ρ (s j) (Pwide j) ∧
      let hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
      let cov := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) (s j) (cg * s j)
      let reserved (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        ∑ dg : Fin (r + 1) → Fin (2 * G.modes),
          sourcedBBFReservedColorChartSum Γ τ e κ κWide ρ (s j) cg hρ hs
            (T.prescription.normalization j) cov (fun i => (dg i).val)
            (fun i => if a i then .sourced m e (Pwide j) else .bulk (Qwide j))
      Summable (fun r => ‖reserved r‖) ∧ Summable (fun r => ‖plane j r‖) ∧
      ‖(∑' r, reserved r) - ∑' r, plane j r‖ ≤
        planarError * Real.exp (-ratePlane * Real.sqrt (N * s j)) * (growth j * M) ∧
      sourcedJetChartDecode Γ e 2 κ ρ (s j / 2)
        (sourcedJetChartAlternating Γ e 2 κ ρ (s j / 2) hρ (half_pos hs) (∑' r, plane j r)) =
        sourcedJetChartDecode Γ e 2 κ ρ (s (j + 1)) (P (j + 1))) →
    ∃ chart : ℕ → SourcedJetChart Γ, chart 0 = seed ∧ ∀ j ≤ J,
      Good j (chart j) ∧
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
      ‖chart j - P j‖ ≤ growth j * (B * C * Real.exp (-rate' * Real.sqrt (N * s j))) := by
  intro cg Λ L hWeight
  obtain ⟨C, hC, hInd⟩ :=
    exists_sourcedChartPrefix_of_scaledStopStep lo rate rate'
      hlo hRate' hRates
  refine ⟨C, hC, ?_⟩
  intro F β x y hb hx w d T hMatched S G hShape hInv UV₀ UV₁ hEven₀ hEven₁ Γ D A u τ s N
    n m site e J κWide bulkCap bulkError planarError M B rateBulk ratePlane Q Qplane Qwide P Pwide
    seed plane hBulkError hPlanarError hM hB hRateBulk hRatePlane hForcing hReserve wave project aug
    prep read Good growth hSeed hInitial hCaps hOrders
  obtain ⟨_, _, hcg, _, _, rfl, rfl, _⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ (zero_lt_one.trans_le hH)
      hI hlo hc₁ hcΓ
  have hL : 0 ≤ L := (div_nonneg hc₁.le hcg.le).trans (le_max_left _ _)
  let R := L * s 0 ^ 2
  have hR : 0 ≤ R := mul_nonneg hL (sq_nonneg _)
  have hBudget (j : ℕ) (hj : j ≤ J) :
      0 ≤ L * s j ^ 2 ∧ L * s j ^ 2 * growth j ≤ R ∧
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * ‖P j‖ + R * (B * C) ≤ 1 :=
    sourcedChart_scaledInductionReserve_of_uniform_caps D.shell j (P j) hL hM
      (hCaps j hj).2.1 (hCaps j hj).2.2 hReserve
  refine hInd Γ D.shell N B R hB hR P seed J
    (fun j => L * max ‖Q j‖ ‖Qplane j‖) (fun j => L * s j ^ 2)
    Good (fun j hj => (hCaps j hj).1) hBudget hSeed hInitial ?_
  intro j hj v hGood hSmall
  obtain ⟨hShell, hPoint, hBal, hRead, hBulk, hBD, hPD, hReserved, hPlanar, hDefect, hNext⟩ :=
    hOrders j hj
  obtain ⟨hζ, hUnit, _, hRes⟩ := T.nativeState_degreeReserves_of_matched_of_wideDegree
    hMatched hρ hWeight j
  have hMass : 0 ≤ growth j * M := mul_nonneg (pow_nonneg (by norm_num) _) hM
  obtain ⟨v', hError, hOdd, hBalance, hZero, hSource, hOut⟩ :=
    T.nativeState_scaledReceivingComparison_of_planarOrders_of_balance hMatched G UV₀ UV₁ hEven₀ hEven₁
      site j κ ρ H I lo c₁ cΓ a K Cp hκ hρ hH hI hlo hc₁ hcΓ ha hCp hK hShape
      (hRate'.le.trans hRates.le) hRateBulk hRatePlane hBulkError hPlanarError hM hMass le_rfl
      hInv (hCaps j hj.le).1 hShell hPoint hUnit hζ hRes e
      (Q j) (Qplane j) (Qwide j) v (P j) (Pwide j) (P (j + 1)) κWide (plane j)
      hSmall hBulk (hCaps j hj.le).2.2 hBD hPD hReserved hPlanar hDefect hNext
      hBal hRead hGood.1 hGood.2.1 hGood.2.2.1 hGood.2.2.2.1 hGood.2.2.2.2
  refine ⟨v', ⟨hZero, hSource, hOdd, hBalance, hOut⟩, hError.trans ?_⟩
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hForcing (Real.exp_nonneg _))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3) _))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
