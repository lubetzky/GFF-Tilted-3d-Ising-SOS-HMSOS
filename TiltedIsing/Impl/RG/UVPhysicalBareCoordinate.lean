-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVCanonicalTaylor
public import TiltedIsing.Impl.RG.UVCanonicalBareCumulant
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopAmbientBand
import TiltedIsing.Impl.RG.TorusFirstStepImageWindowRow
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds

/-! # Physical finite-cutoff Taylor coordinate on the bare UV cumulant -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The physical finite Taylor coordinate reads the integrated bare
cumulant with the retention and field conversion on its exterior leg map. -/
theorem packet9UV_physicalTaylor_eq_bareCoordinate
    {m : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius ((M : ℤ)+k+1))
    (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) (r : ℕ)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let hT := mul_pos hs hL
    let P := packet7C3Parameters D
    let N : ℤ := (M : ℤ)+k+1
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let d := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let B := ((phiGen.comp (gmt20NativeUVExternalGen d)).comp
      (packet7C3SignedFieldProjection e a)).comp (packet7C3FourierMask keep)
    let R := (packet7C3UVRetainedGenerator b c L).comp (phiEmbedGen.comp B)
    let V := nativeUVTorusPotential T s hT hs
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let X (i : Fin (r+m)) := ∫ z, referenceUV_bareSpatialVertex T hT (M+1) V
      (fun j => decide (w j = 1)) (fun j => referenceUV_sourceFourierTest T (n j)) i z
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r m i => cell)
    let K := -nativeUVC3TopBandCovarianceOn T hT top 0 M (M+1)
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let raw g t := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t))
    let p (i : Fin (m+r)) : ℂ := if i.val < r then (P.discriminant : ℂ)⁻¹
      else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
    taylorV2 r raw = ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
      ((∏ i, p i) * (basis _).coord S (ExteriorAlgebra.map R
        (gaussianCovarianceJointCumulant K
          (fun i => referenceUV_externalSubstitution LinearMap.id (X i))))) := by
  intro s T hT P N b c d E e a keep B R V cell X K J raw p
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := hPot T hT hT₁
  rw [packet9UV_physicalTaylor_eq_canonicalCumulant D hL k hs hk top M hM hN htop w n r hS]
  congr 2
  let U (i : Fin (m+r)) :=
    if hi : i.val < r then referenceDensityTorusInteraction T hT (M+1) 1
      (referenceUV_potentialFourier T V)
    else
      let j : Fin m := ⟨i.val-r, by omega⟩
      ∫ z : ReferenceUVSquareTorus T, referenceUV_densityPhase T (-n j) z •
        referenceUV_densityOnTorus T hT (M+1) (decide (w j = 1)) z
  have hc := packet9UV_canonicalCumulant_eq_bareSpatialCumulant (r := r) T hT (M+1)
    V hv.continuous hv.even (fun j => decide (w j = 1)) n K B
  change gaussianCovarianceJointCumulant K (fun i => referenceUV_externalSubstitution B (U i)) =
    gaussianCovarianceJointCumulant K (fun i => referenceUV_externalSubstitution B (X i)) at hc
  change (basis _).coord S (((gmt20NativeRestrictModes b c L).comp phiEmbed)
    (gaussianCovarianceJointCumulant K (fun i => referenceUV_externalSubstitution B (U i)))) = _
  rw [hc]
  simp_rw [referenceUV_externalSubstitution_eq_map_id B]
  rw [gaussianCovarianceJointCumulant_externalMap]
  rw [← packet7C3UVRetainedGenerator_map, phiEmbed, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
  rfl

end TiltedIsing.Impl.RG.Weak51
