-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRetainedNativeCumulant
public import TiltedIsing.Impl.RG.UVPhysicalBareCoordinate
import TiltedIsing.Impl.RG.UVCanonicalFieldRows
import TiltedIsing.Impl.RG.UVOrderedExteriorReadout
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.TorusFirstStepImageWindowRow
import all TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Signed identification of the pinned and physical UV coefficients -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

private theorem pinnedProjection_eq_mapBare
    {r m d : ℕ} [Nonempty (Fin (r+m))] {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) [Fact (0 < T)] (s : ℝ) (hs : 0 < s)
    (hv : Continuous (nativeUVTorusPotential T s hT hs))
    (top : NativeUVC3TopDilation) (M : ℕ) (χ : Fin m → Bool)
    (u : Finset (Fin (2*d))) (hu : Even u.card) (hne : 0 < u.card + m)
    (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode T hT (M+1)) (n : Fin m → ℤ × ℤ) :
    let B := referenceUV_fourierTestMap T hT (M+1) α p
      (fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i))
    let V := nativeUVTorusPotential T s hT hs
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let X (i : Fin (r+m)) := ∫ z, referenceUV_bareSpatialVertex T hT (M+1) V χ
      (fun j => referenceUV_sourceFourierTest T (n j)) i z
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r m i => cell)
    let C := -nativeUVC3TopBandCovarianceOn T hT top 0 M (M+1)
    let μ := nativeUVC3TopCoefficient T s hT hs top 0 M r χ α (packet8UVNativeAnchor hne)
    projectionV2 L (fun i => if !(α i).2 then adaptedMode L (p i).val else -adaptedMode L (p i).val)
      (fun i => (2*Real.pi/L*(n i).1, 2*Real.pi/L*(n i).2))
      (packet9UVNativeCellMeasure L (L/T) μ) =
      ((L : ℂ)^2 / ((L : ℂ)^(2*u.card) * (T : ℂ)^2)) *
        (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
          (ExteriorAlgebra.map B (gaussianCovarianceJointCumulant C
            (fun i => referenceUV_externalSubstitution LinearMap.id (X i))))) := by
  intro B V cell X C μ
  rw [projectionV2_nativeRetainedCoefficient_eq_bareCumulant (r := r) hL hT s hs hv
    top 0 M (M+1) (Nat.zero_le _) le_rfl χ u hu hne α p n]
  conv_lhs =>
    pattern referenceUV_externalSubstitution _ _
    rw [referenceUV_externalSubstitution_eq_map_id]
  rw [gaussianCovarianceJointCumulant_externalMap]
  rfl

private theorem signedTaylor_mulProjection {sign coordPhysical coordPinned lengthFactor areaFactor
    coeff source signedField physical pinned : ℂ}
    (hSign : sign * coordPhysical = signedField * coordPinned)
    (hPhys : physical = coeff * (source * coordPhysical))
    (hPin : pinned = areaFactor * (coeff * coordPinned))
    (hArea : lengthFactor * areaFactor = 1) :
    sign * physical = source * signedField * lengthFactor * pinned := by
  rw [hPhys, hPin]
  calc
    _ = coeff * source * (sign * coordPhysical) := by ring
    _ = coeff * source * (signedField * coordPinned) := by rw [hSign]
    _ = coeff * source * (signedField * coordPinned) * (lengthFactor * areaFactor) := by
      rw [hArea, mul_one]
    _ = _ := by ring

/-- The positive even retained field word has the same signed finite
Taylor coefficient as the pinned Fourier projection, with each
term of the physical coordinate conversion displayed explicitly. -/
theorem packet9UV_signedTaylor_eq_pinnedProjection
    {m d : ℕ} (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius ((M : ℤ)+k+1))
    (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) (r : ℕ) [Nonempty (Fin (r+m))]
    (u : Finset (Fin (2*d))) (hu : Even u.card) (hu_pos : 0 < u.card)
    (v : Fin u.card → IRPair (packet7InitialRadius D) L × Bool) (hv : Function.Injective v) :
    let c := packet7InitialRadius D
    let s := c / 2
    let T := s*L
    let P := packet7C3Parameters D
    let F : ℂ := Real.sqrt (s^3 * P.sqrtDisc)
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let ix i := (irEquiv c L) (v i).1
    let S := Finset.univ.image fun i => phiIdx (ix i) (v i).2
    let sign := (basis _).repr ((List.ofFn fun i => phi (v i).2 (ix i)).prod) S
    let raw g t := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L ((M : ℤ)+k+1) t))
    let α := fun i => (decide ((v i).1.2 = 1), !(v i).2)
    let μ := nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r
      (fun i => decide (w i = 1)) α (packet8UVNativeAnchor (by omega))
    let factor := (∏ i : Fin (m+r), if i.val < r then (P.discriminant : ℂ)⁻¹
      else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)) *
      (∏ i : Fin u.card, (if (v i).2 then F else -F) / (T : ℂ)^2) *
      ((L : ℂ)^(2*u.card)*(T : ℂ)^2/(L : ℂ)^2)
    sign * taylorV2 r raw = factor *
      projectionV2 L (fun i => if (v i).2 then adaptedMode L (v i).1.1.val
        else -adaptedMode L (v i).1.1.val)
        (fun i => (2*Real.pi/L*(n i).1, 2*Real.pi/L*(n i).2))
        (packet9UVNativeCellMeasure L (L/T) μ) := by
  classical
  intro c s T P F J ix S sign raw α μ factor
  let hT := mul_pos hs hL
  let b := gmt20NativeUVRadius ((M : ℤ)+k+1)
  let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
  let e := ((irEquiv b L).symm.toEmbedding.trans
    (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
  let q (i : Fin u.card) := phiIdx (ix i) (v i).2
  have hq : Function.Injective q := by
    intro i j h
    obtain ⟨hp, hb⟩ := phiIdx_inj.mp h
    exact hv (Prod.ext ((irEquiv c L).injective hp) hb)
  have hcard : S.card = u.card := by
    change (Finset.univ.image q).card = _
    rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
  have hqS (i : Fin u.card) : q i ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let Q : Fin u.card ≃ S := Equiv.ofBijective (fun i => ⟨q i, hqS i⟩)
    ⟨fun i j h => hq (congrArg Subtype.val h), fun j => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin u.card) := Q.trans (S.orderIsoOfFin hcard).symm.toEquiv
  have hσ (i : Fin u.card) : q i = S.orderEmbOfFin hcard (σ i) := by
    change (Q i).val = ((S.orderIsoOfFin hcard) ((S.orderIsoOfFin hcard).symm (Q i))).val
    rw [OrderIso.apply_symm_apply]
  have hsign : sign = (σ.sign : ℂ) := packet9UV_physicalWordSign_eq_perm S hcard σ q hσ
  have hS : S.Nonempty := ⟨q ⟨0, hu_pos⟩, hqS _⟩
  have hsub : irModes c L ⊆ irModes b L := by
    intro z hz
    by_contra hb
    have hc : 0 < c := by dsimp [c, s] at hs ⊢; linarith
    exact (not_lt_of_ge (hN.trans (le_planeNorm_of_not_mem_irModes (hc.trans_le hN) hL hb)))
      (Finset.mem_filter.mp hz).2
  let j (i : Fin u.card) : IRPair b L := (⟨(v i).1.1.val, hsub (v i).1.1.property⟩, (v i).1.2)
  let p (i : Fin u.card) : ReferenceDensityRetainedMode T hT (M+1) :=
    (packet7C3_uvMode_topEmbedding s L hs hL k hk M (j i)).2
  let a : ℂ := F⁻¹
  let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
  let A := (packet7C3UVRetainedGenerator b c L).comp (phiEmbedGen.comp
    (((phiGen.comp (gmt20NativeUVExternalGen (irDim b L))).comp
      (packet7C3SignedFieldProjection e a)).comp (packet7C3FourierMask keep)))
  let G (i : Fin u.card) : GeneratorSpace d := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
  let B := referenceUV_fourierTestMap T hT (M+1) α p G
  have hG : G = fun i => Pi.single (u.orderEmbOfFin rfl i) 1 := by
    funext i
    exact Pi.basisFun_apply ℂ (Fin (2*d)) _
  let C := -nativeUVC3TopBandCovarianceOn T hT top 0 M (M+1)
  let V := nativeUVTorusPotential T s hT hs
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T/2))
  let X (i : Fin (r+m)) := ∫ z, referenceUV_bareSpatialVertex T hT (M+1) V
    (fun j => decide (w j = 1)) (fun j => referenceUV_sourceFourierTest T (n j)) i z
    ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r m i => cell)
  let Y := gaussianCovarianceJointCumulant C
    (fun i => referenceUV_externalSubstitution LinearMap.id (X i))
  let cRow (i : Fin u.card) : ℂ := (if (v i).2 then F else -F) / (T : ℂ)^2
  have hTnz : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hrows (l : Fin (2*Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))))
      (i : Fin u.card) :
      A (Pi.single l 1) (S.orderEmbOfFin hcard (σ i)) =
        cRow i * B (Pi.single l 1) (u.orderEmbOfFin rfl i) := by
    have hi := packet9UV_canonicalFieldReadout_row D hL k hs hk top M hM (!(v i).2)
      (j i) (v i).1.1.property l
    rw [← hσ]
    simp only [B]
    rw [hG, packet9UV_fourierTestMap_row T hT (M+1) u α p i l]
    have hcanon : e (irEquiv b L (j i)) = E ((α i).1, p i) := by
      simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Equiv.symm_apply_apply]
      apply congrArg E
      exact Prod.ext rfl rfl
    simp only [Bool.not_not] at hi
    change A (Pi.single l 1) (q i) = _ at hi
    rw [hi, hcanon]
    cases hb : (v i).2 <;>
      simp only [α, cRow, hb, Bool.not_true, Bool.not_false, ite_true, inv_inv] <;>
      split <;> simp [hTnz, F] <;> rfl
  have hExterior := packet9UV_orderedExteriorCoord_eq_prod_mul_of_rows
    (d := 2 * irDim c L) (by omega) S u hcard σ A B cRow hrows Y
  change (σ.sign : ℂ) * (basis _).coord S (ExteriorAlgebra.map A Y) =
    (∏ i, cRow i) * (monomialBasis d).coord u (ExteriorAlgebra.map B Y) at hExterior
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hV := hPot T hT hT₁
  have hPinned := pinnedProjection_eq_mapBare (r := r) hL hT s hs hV.continuous top M
    (fun i => decide (w i = 1)) u hu (by omega) α p n
  have hModes :
      (fun i => if !(α i).2 then adaptedMode L (p i).val else -adaptedMode L (p i).val) =
        (fun i => if (v i).2 then adaptedMode L (v i).1.1.val else -adaptedMode L (v i).1.1.val) := by
    funext i
    simp [α, p, packet7C3_uvMode_topEmbedding, j] <;> rfl
  let area : ℂ := (L : ℂ)^2/((L : ℂ)^(2*u.card)*(T : ℂ)^2)
  let mode (i : Fin u.card) := if (v i).2 then adaptedMode L (v i).1.1.val
    else -adaptedMode L (v i).1.1.val
  let test (i : Fin m) := (2*Real.pi/L*(n i).1, 2*Real.pi/L*(n i).2)
  change projectionV2 L _ test (packet9UVNativeCellMeasure L (L/T) μ) =
    area * (_ * (monomialBasis d).coord u (ExteriorAlgebra.map B Y)) at hPinned
  rw [hModes] at hPinned
  have hTaylor := packet9UV_physicalTaylor_eq_bareCoordinate D hL k hs hk hT₁ top M hM
    hN htop w n r hS
  let coeff : ℂ := ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹
  let source : ℂ := ∏ i : Fin (m+r), if i.val < r then (P.discriminant : ℂ)⁻¹
    else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
  let signedField : ℂ := ∏ i, cRow i
  let pinScale : ℂ := ((L : ℂ)^(2*u.card)*(T : ℂ)^2)/(L : ℂ)^2
  have hArea : pinScale * area = 1 := by
    dsimp [pinScale, area]
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne', hTnz] <;> ring
  have hPhys : taylorV2 r raw =
      coeff * (source * (basis _).coord S (ExteriorAlgebra.map A Y)) := hTaylor
  have hPin : projectionV2 L mode test (packet9UVNativeCellMeasure L (L/T) μ) =
      area * (coeff * (monomialBasis d).coord u (ExteriorAlgebra.map B Y)) := hPinned
  change sign * taylorV2 r raw = source * signedField * pinScale *
    projectionV2 L mode test (packet9UVNativeCellMeasure L (L/T) μ)
  rw [hsign]
  exact signedTaylor_mulProjection hExterior hPhys hPin hArea

end TiltedIsing.Impl.RG.Weak51
