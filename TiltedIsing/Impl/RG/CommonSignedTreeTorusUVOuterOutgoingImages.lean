-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
public import TiltedIsing.Impl.RG.TorusFirstStepImageExternalLines
import Mathlib.Tactic

/-! # Lifted outgoing lines on the physical outer Fourier carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- One signed image of the ordinary outgoing convolution at the actual
outer cutoff. The white field uses output minus input and the black
field uses input minus output, with their original balance factors. -/
@[expose] noncomputable def physicalTorusOuterOutgoingImage
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    (colour : Fin 2) (x : HexCoord) (o : HexVertex) (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  let pair (a b : HexCoord) :=
    ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ γ.val * f (R (a - b) + γ.val))
  if colour = 0 then
    if o.2 = true then -((r / Real.sqrt cut.cutoff.d.val : ℝ) : ℂ) * pair o.1 x else 0
  else
    if o.2 = false then ((r * Real.sqrt cut.cutoff.d.val : ℝ) : ℂ) * pair x o.1 else 0

/-- The signed outgoing images sum to the original quotient entry
before the reflected Fourier map. Input and output lifts are arbitrary
representatives of the specified slots. -/
theorem physicalTorusOuterOutgoingImage_hasSum
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) (j : Fin (2*d))
    (x : HexCoord) (o : HexVertex)
    (hx : (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T p.1)
    (ho : quotientHex (rgPeriodLattice T.basis) o = out j) :
    let f := physicalTorusOuterOutgoingImage (T := T) cut y r p.2 x o
    Summable (fun γ => ‖f γ‖) ∧ HasSum f
      ((torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out p).2 j) := by
  intro f
  let R := torusFirstStepModeCoordinates
  let Γ := torusFirstStepModePeriodLattice T
  let m := torusFirstStepModeQuotientEquiv T
  let E := torusFirstStepActualExternalQuotientValue (T := T) cut y 0
  let τ := torusFirstStepOrientationCharacter y
  let K := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  let pair (a b : HexCoord) (γ : Γ) :=
    ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ γ.val * K (R (a - b) + γ.val))
  obtain ⟨a, ha, hpair⟩ := torusFirstStep_externalPair_weightedImage_hasSum cut
  have hp (u v : HexCoord) : Summable (fun γ => ‖pair u v γ‖) ∧
      HasSum (pair u v) (E (m (u : HexCoord ⧸ rgPeriodLattice T.basis) -
        m (v : HexCoord ⧸ rgPeriodLattice T.basis))) := by
    have h := hpair T y 0 u v
    have he : (R (u - v) : HexCoord ⧸ Γ) =
        m (u : HexCoord ⧸ rgPeriodLattice T.basis) - m (v : HexCoord ⧸ rgPeriodLattice T.basis) := by
      have hq : ((u - v : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
          (u : HexCoord ⧸ rgPeriodLattice T.basis) - (v : HexCoord ⧸ rgPeriodLattice T.basis) :=
        map_sub (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) u v
      rw [← map_sub m, ← hq]
      exact (torusFirstStepModeQuotientEquiv_mk T (u - v)).symm
    constructor
    · apply h.2.1.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro γ
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    · rw [← he]
      exact h.1
  have hj : (o.1 : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1 := congrArg Prod.fst ho
  have hc : o.2 = (out j).2 := congrArg Prod.snd ho
  by_cases hwhite : p.2 = 0
  · cases hcol : (out j).2
    · rw [show f = fun _ : Γ => 0 by
        funext γ
        simp [f, physicalTorusOuterOutgoingImage, hwhite, hc, hcol]]
      simp [torusFirstTreesPhysicalSiteVector, hwhite, hcol]
      exact hasSum_zero
    · obtain ⟨hs, he⟩ := hp o.1 x
      rw [hx, hj] at he
      let c : ℂ := -((r / Real.sqrt cut.cutoff.d.val : ℝ) : ℂ)
      rw [show f = fun γ => c * pair o.1 x γ by
        funext γ
        simp [f, physicalTorusOuterOutgoingImage, hwhite, hc, hcol, c, pair, τ, R, K]]
      refine ⟨by simpa only [norm_mul] using hs.mul_left ‖c‖, ?_⟩
      simpa only [torusFirstTreesPhysicalSiteVector, hwhite, hcol, ite_true, E, m, c] using he.mul_left c
  · cases hcol : (out j).2
    · obtain ⟨hs, he⟩ := hp x o.1
      rw [hx, hj] at he
      let c : ℂ := ((r * Real.sqrt cut.cutoff.d.val : ℝ) : ℂ)
      rw [show f = fun γ => c * pair x o.1 γ by
        funext γ
        simp [f, physicalTorusOuterOutgoingImage, hwhite, hc, hcol, c, pair, τ, R, K]]
      refine ⟨by simpa only [norm_mul] using hs.mul_left ‖c‖, ?_⟩
      simpa only [torusFirstTreesPhysicalSiteVector, hwhite, hcol, ite_false, ite_true, E, m, c] using
        he.mul_left c
    · rw [show f = fun _ : Γ => 0 by
        funext γ
        simp [f, physicalTorusOuterOutgoingImage, hwhite, hc, hcol]]
      simp [torusFirstTreesPhysicalSiteVector, hwhite, hcol]
      exact hasSum_zero

private theorem outerSiteLift_wordVector
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    physicalTorusUVSiteLift cut y r out (physicalTorusOuterWordVector p) =
      (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out p).2 := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  rcases p with ⟨i, c⟩
  fin_cases c <;> dsimp only
  · change physicalTorusUVSiteLift cut y r out (physicalTorusOuterWordVector (i, 0)) = _
    have h : whiteVector i = (Pi.basisFun ℂ (Fin (2*n))) ⟨n + i.val, by omega⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    rw [show physicalTorusOuterWordVector (i, 0) = whiteVector i by
      simp [physicalTorusOuterWordVector], h, physicalTorusUVSiteLift, Module.Basis.constr_basis]
    simp [n]
  · change physicalTorusUVSiteLift cut y r out (physicalTorusOuterWordVector (i, 1)) = _
    have h : blackVector i = (Pi.basisFun ℂ (Fin (2*n))) (i.castLE (by omega)) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [show physicalTorusOuterWordVector (i, 1) = blackVector i by
      simp [physicalTorusOuterWordVector], h, physicalTorusUVSiteLift, Module.Basis.constr_basis]
    simp

/-- Every actual retained Fourier entry is the absolute signed sum of
the outgoing site labels and their image lines. The coefficients of
the linear map are the original reflected Fourier map, dual and outer
projection, so this transport keeps the exterior assignment fixed.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterSiteMap_coord_hasSum_outgoingImages
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2)
    (j : Fin (2*G.modes)) (x : HexCoord) (o : Fin (2*d) → HexVertex)
    (hx : (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T p.1)
    (ho : ∀ l, quotientHex (rgPeriodLattice T.basis) (o l) = out l) :
    let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p
    let P := (G.projection O 0).comp ((firstBulkDualGeneratorMap G.modes).comp φ)
    let Γ := torusFirstStepModePeriodLattice T
    let row (a : Fin (2*d) × Γ) :=
      physicalTorusOuterOutgoingImage cut G.twist r p.2 x (o a.1) a.2 * P (Pi.single a.1 1) j
    Summable (fun a => ‖row a‖) ∧ HasSum row
      (physicalTorusOuterSiteMap G O cut r out (physicalTorusOuterWordVector p) j) := by
  intro φ P Γ row
  let v := (torusFirstTreesPhysicalSiteVector T cut G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out p).2
  have hf (l : Fin (2*d)) := physicalTorusOuterOutgoingImage_hasSum cut G.twist r out p l x (o l) hx (ho l)
  have hsum (l : Fin (2*d)) : Summable (fun γ : Γ => ‖row (l, γ)‖) := by
    simpa only [row, norm_mul] using (hf l).1.mul_right ‖P (Pi.single l 1) j‖
  have habs : Summable (fun a => ‖row a‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hsum, Summable.of_finite⟩
  refine ⟨habs, habs.of_norm.hasSum_iff.mpr ?_⟩
  rw [habs.of_norm.tsum_prod, tsum_fintype]
  change (∑ l, ∑' γ : Γ, row (l, γ)) = P (physicalTorusUVSiteLift cut G.twist r out
    (physicalTorusOuterWordVector p)) j
  rw [outerSiteLift_wordVector]
  change (∑ l, ∑' γ : Γ, row (l, γ)) = P v j
  have hv : v = ∑ l : Fin (2*d), v l • (Pi.single l 1 : GeneratorSpace d) := by
    simpa using ((Pi.basisFun ℂ (Fin (2*d))).sum_repr v).symm
  conv_rhs => rw [hv, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact ((hf l).2.mul_right (P (Pi.single l 1) j)).tsum_eq

end TiltedIsing.Impl.RG.Packet3

