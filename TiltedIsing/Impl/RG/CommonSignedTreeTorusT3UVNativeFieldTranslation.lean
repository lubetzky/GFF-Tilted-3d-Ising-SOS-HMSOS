-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRoot
public import TiltedIsing.Impl.Transfer.LastModeMovingChartTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslationReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments

/-! # Translation at each connected order on the native UV grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem nativeUVGauge_comp_diagonal {m : ℕ} (a b : Fin m → ℂ) :
    (physicalT3ModeGauge a).comp (physicalTorusFieldDiagonalScaling b) =
      (physicalTorusFieldDiagonalScaling b).comp (physicalT3ModeGauge a) := by
  apply nativeGeneratorMap_ext <;> intro i <;>
    simp only [LinearMap.comp_apply, physicalT3ModeGauge_black, physicalT3ModeGauge_white,
      physicalTorusFieldDiagonalScaling_black, physicalTorusFieldDiagonalScaling_white,
      map_smul, smul_smul, mul_comm]

private theorem nativeUVRetained_comp_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (d : Q[T]) :
    let R := physicalT3NativeSiteTranslate T d
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let a (i : Fin G.modes) := (G.grid i).2 (torusFirstStepModeQuotientEquiv T d)
    (physicalT3ModeGauge a).comp L = L.comp (gaussianGeneratorMap R R) := by
  intro R L a
  let Q := physicalT3ModeGauge a
  let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
  let B := physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let E := physicalTorusUVSiteLift cut G.twist r G.sites
  let F := (G.projection O 0).comp ((firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val)
      G.sites G.grid (movingNativeChart O).shell.p))
  let M := gaussianGeneratorMap R R
  let U := nativeUVOutputTranslate G d
  have hP : Q.comp P = P.comp Q := nativeGauge_comp_projection _ _
  have hB : Q.comp B = B.comp Q := nativeUVGauge_comp_diagonal _ _
  have hF : Q.comp F = F.comp U := nativeUVOutputMap_comp_translate G O
    (movingNativeChart O).shell.p (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) d
  have hE : U.comp E = E.comp M := nativeUVSiteLift_comp_translate G cut r d
  have hL v : L v = P (B (F (E v))) := by
    simp only [L, physicalTorusUVRetainedSiteMap, if_true, LinearMap.comp_apply, P, B, F, E]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, hL]
  calc
    Q (P (B (F (E v)))) = P (Q (B (F (E v)))) :=
      LinearMap.congr_fun hP _
    _ = P (B (Q (F (E v)))) := congrArg P (LinearMap.congr_fun hB _)
    _ = P (B (F (U (E v)))) := congrArg (fun z => P (B z)) (LinearMap.congr_fun hF _)
    _ = P (B (F (E (M v)))) := congrArg (fun z => P (B (F z))) (LinearMap.congr_fun hE _)

private theorem nativeUVSiteLog_map_of_equivariant
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (M : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (Q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (V : Algebra n) (k : ℕ)
    (hL : Q.comp L = L.comp M)
    (hC : ∀ Z, gaussianCovarianceFunctional C (ExteriorAlgebra.map M Z) =
      gaussianCovarianceFunctional C Z)
    (hV : ExteriorAlgebra.map M V = V) :
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap
    let field := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E V) k
    ExteriorAlgebra.map Q field = field := by
  intro E field
  let f := LinearMap.id.prod L
  have hComm : (M.prodMap Q).comp f = f.comp M := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl (LinearMap.congr_fun hL v)
  have hVpow (j : ℕ) : ExteriorAlgebra.map M (V^j) = V^j := by rw [map_pow, hV]
  unfold field
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 1
  apply PowerSeries.ext
  intro j
  simp only [PowerSeries.coeff_mk, firstSourceExternalMomentSeries]
  congr 1
  change ExteriorAlgebra.map Q (externalCovarianceFunctional C (ExteriorAlgebra.map f (V^j))) =
    externalCovarianceFunctional C (ExteriorAlgebra.map f (V^j))
  rw [← externalCovarianceFunctional_naturality_of_invariant C M Q hC,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hComm,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hVpow]

/-- Translation fixes each native zero-source field order on the supplied
member. Naturality is applied to the formal moment coefficients with the
same absorbed site covariance and retained map at every order. -/
theorem physicalT3_uvNativeFieldOrder_map_translation_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hf : S.family = P.fast i)
    (hy : hf ▸ S.member = y) (r : ℝ) (hr : r ≠ 0) (k : ℕ)
    (x : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let field := physicalTorusUVSiteFieldLogOrder F β ξ hT G S (P.O i y) (P.cut i) r G.sites X 0 k
    ExteriorAlgebra.map (lastMode_gridTranslation _ G.grid x) field = field := by
  intro X field
  let O := P.O i y
  let cut := P.cut i
  let d := (torusFirstStepModeQuotientEquiv T).symm x
  let a (j : Fin G.modes) := (G.grid j).2 x
  let Q := physicalT3ModeGauge a
  let τ := physicalT3NativeSiteTranslate T d
  let M := gaussianGeneratorMap τ τ
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist ∅ 0
  have hL : Q.comp L = L.comp M := by
    have h := nativeUVRetained_comp_translate G S O cut r d
    dsimp only at h
    rw [(torusFirstStepModeQuotientEquiv T).apply_symm_apply x] at h
    exact h
  have hC : ∀ Z, gaussianCovarianceFunctional C (ExteriorAlgebra.map M Z) =
      gaussianCovarianceFunctional C Z := by
    intro Z
    have hc := LinearMap.congr_fun (gaussianCovarianceFunctional_naturality C τ τ) Z
    rw [physicalT3_nativeUVEffectiveSiteCovariance_translate_on_member P i y G S hf hy r hr 0 d] at hc
    exact hc
  have hV : ExteriorAlgebra.map M V = V :=
    physicalT3_nativeUVBareSiteInsertion_map_translation F β hβ ξ hξ hT cut G.twist d
  have hX : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) X = 0 := by
    funext e
    simp [X, torusFirstStepProjectSources]
  change ExteriorAlgebra.map Q field = field
  unfold field physicalTorusUVSiteFieldLogOrder
  simp only [Finset.image_empty, hX]
  exact nativeUVSiteLog_map_of_equivariant C L M Q V k hL hC hV

end

end TiltedIsing.Impl.RG.Packet3
