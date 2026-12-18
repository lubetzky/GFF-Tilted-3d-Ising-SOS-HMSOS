-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAbsorbedSymbol
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
import TiltedIsing.Impl.RG.TorusFirstStepExternalFourierInversion
import Mathlib.Tactic

/-! # Signed Fourier waves of the UV site covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem siteFourier_finset_sum {Q : Type*} [Fintype Q] [inst : Fintype (Q × Bool)]
    (f : Q → ℂ) (b : Bool) :
    (∑ z : Q × Bool, if z.2 = b then f z.1 else 0) = ∑ z : Q, f z := by
  have h : @Finset.univ _ inst = @Finset.univ _ (instFintypeProd Q Bool) := by
    ext z
    simp
  rw [h]
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool]

/-- The two signed wave coefficients for a single spatial basis vector.
The site reversal and the signed dual transpose are both retained. -/
theorem physicalTorusUVDualGrid_basis
    {T : RGTorusShape} {d m : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin (2*d)) (i : Fin m) :
    let f := lastModeFourierNormalization T
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let b := (out j).2
    let v := (torusFirstStepGeneratorColorEquiv m)
      (firstBulkDualGeneratorMap m (lastModeSpatialGridMap y rB rW out grid p (Pi.single j 1)))
    (v.1 i = if b then 0 else -(f⁻¹ * torusFirstStepModeGauge y * (rW : ℂ)⁻¹) * (grid i).2 x) ∧
    (v.2 i = if b then (f * n⁻¹ * (rB : ℂ)⁻¹) * (grid i).2 (-x) else 0) := by
  classical
  intro f n x b v
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let vol : ℂ := Fintype.card (HexCoord ⧸ Γ)
  let C := torusFirstStepGeneratorColorEquiv m
  have hvol : vol ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by fin_cases w <;> decide
  have hw (w : Fin 2) : (jetWhiteLabel w).val % 2 ≠ 0 := by fin_cases w <;> decide
  have hbfl (w : Fin 2) : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have hwfl (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have hsingle (w : Fin 2) (η : AddChar (HexCoord ⧸ Γ) ℂ) :
      (Pi.single (grid.symm (w, η)) 1 : Fin m → ℂ) i =
        if (w, η) = grid i then 1 else 0 := by
    rw [Pi.single_apply]
    congr 1
    exact propext ⟨fun h => grid.symm_apply_eq.mp h.symm,
      fun h => (grid.symm_apply_eq.mpr h).symm⟩
  have hsum (a : FiniteVolumeBBFGrid Γ → ℂ) :
      (∑ w : Fin 2, ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
        a (w, η) * (if (w, η) = grid i then 1 else 0)) = a (grid i) := by
    rw [← Fintype.sum_prod_type (fun u : FiniteVolumeBBFGrid Γ =>
      a u * (if u = grid i then 1 else 0))]
    simp [mul_ite]
  cases bval : (out j).2
  · have hv :
        (C (∑ w : Fin 2, finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (jetWhiteLabel w) JetMultiIndex.zero (-x))).2 i = (grid i).2 x := by
      simp only [finiteVolumeBBFSiteField, finiteVolumeBBFGridField, hw, hwfl, jetLegMultiplier_zero,
        one_mul, ite_false, finiteVolumeBBFCharge, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv,
        map_sum, map_smul, C, siteColourCoords_white, Prod.snd_sum, Prod.smul_mk, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, hsingle]
      exact hsum (fun a => a.2 x)
    have hz := (siteGridMap_coord_zero y rB rW out grid p j).1 bval
    constructor
    · dsimp only [v]
      rw [lastModeSpatialGridMap_single, siteColourCoords_dual]
      simp only [b, bval, Bool.false_eq_true, ite_false, map_smul, Prod.smul_mk,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      change -(vol⁻¹ * (f⁻¹ * (vol * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹))) *
          (C (∑ w : Fin 2, finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (jetWhiteLabel w) JetMultiIndex.zero (-x))).2 i) = _
      rw [hv]
      field_simp [hvol]
      <;> ring
    · simpa only [v, b, bval, Bool.false_eq_true, ite_false, ← Pi.basisFun_apply, Pi.zero_apply, LinearMap.comp_apply]
        using congrFun hz i
  · have hv :
        (C (∑ w : Fin 2, finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (jetBlackLabel w) JetMultiIndex.zero (-x))).1 i = vol⁻¹ * (grid i).2 (-x) := by
      simp only [finiteVolumeBBFSiteField, finiteVolumeBBFGridField, hb, hbfl, jetLegMultiplier_zero,
        one_mul, ite_true, finiteVolumeBBFCharge, map_sum, map_smul,
        C, siteColourCoords_black, Prod.fst_sum, Prod.smul_mk, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, hsingle]
      calc
        _ = vol⁻¹ * (∑ w : Fin 2, ∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
            η (-x) * (if (w, η) = grid i then 1 else 0)) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          apply Finset.sum_congr rfl
          intro η _
          ring
        _ = _ := by rw [hsum (fun a => a.2 (-x))]
    have hz := (siteGridMap_coord_zero y rB rW out grid p j).2 bval
    constructor
    · simpa only [v, b, bval, ite_true, ← Pi.basisFun_apply, Pi.zero_apply, LinearMap.comp_apply] using congrFun hz i
    · dsimp only [v]
      rw [lastModeSpatialGridMap_single, siteColourCoords_dual]
      simp only [b, bval, ite_true, map_smul, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
      change (vol * (f * (n⁻¹ * (rB : ℂ)⁻¹))) *
          (C (∑ w : Fin 2, finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (jetBlackLabel w) JetMultiIndex.zero (-x))).1 i = _
      rw [hv]
      field_simp [hvol]
      <;> ring

/-- On a mode where the external profile is one, the site lift restores
the two original waves. The opposite colour signs give a positive
covariance with the original mode gauge. -/
theorem physicalTorusUVDualGrid_site
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0) (p : Fin 2 → ℝ × ℝ)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (i : Fin G.modes)
    (hslow : 0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := torusFirstStepModeQuotientEquiv T
    let x j := m (rgBerezinCoordinateIndex T j)
    let η := (G.grid i).2
    let f := lastModeFourierNormalization T
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let E := physicalTorusUVSiteLift cut G.twist r G.sites
    let D := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid p)
    (C (D (E (blackVector b)))).1 i = -(f⁻¹ * torusFirstStepModeGauge G.twist) * η (x b) ∧
    (C (D (E (whiteVector w)))).2 i = -(f * n⁻¹) * η (-(x w)) := by
  classical
  intro n m x η f C E D
  let Γ := torusFirstStepModePeriodLattice T
  let F := torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let gauge := torusFirstStepModeGauge G.twist
  let out := G.sites
  have hd := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hrB : (rB : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hr hd.ne'
  have hrW : (rW : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hr hd.ne'
  let LB : GeneratorSpace G.sitePairs →ₗ[ℂ] ℂ :=
    ((LinearMap.proj i).comp (LinearMap.fst ℂ _ _)).comp (C.toLinearMap.comp D)
  let LW : GeneratorSpace G.sitePairs →ₗ[ℂ] ℂ :=
    ((LinearMap.proj i).comp (LinearMap.snd ℂ _ _)).comp (C.toLinearMap.comp D)
  have expand (v : GeneratorSpace G.sitePairs) :
      v = ∑ j, v j • (Pi.single j 1 : GeneratorSpace G.sitePairs) := by
    simpa using ((Pi.basisFun ℂ (Fin (2 * G.sitePairs))).sum_repr v).symm
  have hb (j : Fin (2 * G.sitePairs)) : LB (Pi.single j 1) =
      if (out j).2 then 0
      else -(f⁻¹ * gauge * (rW : ℂ)⁻¹) * η (m (out j).1) :=
    (physicalTorusUVDualGrid_basis G.twist rB rW out G.grid p j i).1
  have hw (j : Fin (2 * G.sitePairs)) : LW (Pi.single j 1) =
      if (out j).2 then (f * n⁻¹ * (rB : ℂ)⁻¹) * η (-(m (out j).1)) else 0 :=
    (physicalTorusUVDualGrid_basis G.twist rB rW out G.grid p j i).2
  let perm : Fin (2 * G.sitePairs) ≃ ((HexCoord ⧸ Γ) × Bool) :=
    out.trans (Equiv.prodCongr m.toEquiv (Equiv.refl Bool))
  have hblack :
      LB (E (blackVector b)) = -(f⁻¹ * gauge) *
        ∑ z : HexCoord ⧸ Γ, F (x b - z) * η z := by
    conv_lhs => rw [expand (E (blackVector b)), map_sum]
    simp only [map_smul, smul_eq_mul, hb]
    conv_lhs => rw [physicalTorusUVSiteLift_black, torusFirstTreesPhysicalSiteVector]
    dsimp only
    rw [Finset.mul_sum, ← siteFourier_finset_sum (fun z : HexCoord ⧸ Γ =>
      -(f⁻¹ * gauge) * (F (x b - z) * η z)) false]
    apply Fintype.sum_equiv perm
    intro j
    change _ = if (out j).2 = false then -(f⁻¹ * gauge) *
      (F (x b - m (out j).1) * η (m (out j).1)) else 0
    cases h : (G.sites j).2
    · have h' : (out j).2 = false := h
      simp only [one_ne_zero, ite_false, h, h', ite_true, Bool.false_eq_true]
      change ((rW : ℂ) * F (x b - m (out j).1)) *
        (-(f⁻¹ * gauge * (rW : ℂ)⁻¹) * η (m (out j).1)) = _
      field_simp [hrW]
    · have h' : (out j).2 = true := h
      simp only [h', ite_true, mul_zero, Bool.true_eq_false, ite_false]
  have hwhite :
      LW (E (whiteVector w)) = -(f * n⁻¹) *
        ∑ z : HexCoord ⧸ Γ, F (z - x w) * η (-z) := by
    conv_lhs => rw [expand (E (whiteVector w)), map_sum]
    simp only [map_smul, smul_eq_mul, hw]
    conv_lhs => rw [physicalTorusUVSiteLift_white, torusFirstTreesPhysicalSiteVector]
    dsimp only
    rw [Finset.mul_sum, ← siteFourier_finset_sum (fun z : HexCoord ⧸ Γ =>
      -(f * n⁻¹) * (F (z - x w) * η (-z))) true]
    apply Fintype.sum_equiv perm
    intro j
    change _ = if (out j).2 = true then -(f * n⁻¹) *
      (F (m (out j).1 - x w) * η (-(m (out j).1))) else 0
    cases h : (G.sites j).2
    · have h' : (out j).2 = false := h
      simp only [h', Bool.false_eq_true, ite_false, mul_zero]
    · have h' : (out j).2 = true := h
      simp only [h, h', ite_true]
      change (-(rB : ℂ) * F (m (out j).1 - x w)) *
        ((f * n⁻¹ * (rB : ℂ)⁻¹) * η (-(m (out j).1))) = _
      field_simp [hrB]
  constructor
  · change LB (E (blackVector b)) = _
    rw [hblack]
    congr 1
    simpa only [F, η, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv] using
      torusFirstStep_actualExternal_whiteWave_eq cut G.twist hsep η⁻¹ hslow (x b)
  · change LW (E (whiteVector w)) = _
    rw [hwhite]
    congr 1
    simpa only [F, η, AddChar.inv_apply', AddChar.map_neg_eq_inv] using
      torusFirstStep_actualExternal_blackWave_eq cut G.twist hsep η⁻¹ hslow (x w)

/-- The correction in the effective site covariance is an original
character sum with the physical site gauge. This turns its line and
Gram estimates into estimates of the absorbed multiplier. -/
theorem physicalTorusUVEffectiveSiteCovariance_eq_fourier_of_plateau
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (j : Fin 2)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O j i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let x := torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T b - rgBerezinCoordinateIndex T w)
    let g i := physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i
    physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j b w =
      witnessMovingPhysicalSiteCovariance T S.family S.member G.twist b w +
        torusFirstStepModeGauge G.twist * n⁻¹ * ∑ i, g i * (G.grid i).2 x := by
  classical
  intro n x g
  let f := lastModeFourierNormalization T
  have hf : f ≠ 0 := by
    unfold f lastModeFourierNormalization
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  let m := torusFirstStepModeQuotientEquiv T
  let X j := m (rgBerezinCoordinateIndex T j)
  let E := physicalTorusUVSiteLift cut G.twist r G.sites
  let D := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid (movingNativeChart O).shell.p)
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let B i := (C (D (E (blackVector b)))).1 i
  let W i := (C (D (E (whiteVector w)))).2 i
  change _ + ∑ a, ∑ i, B a * Matrix.diagonal g a i * W i = _
  congr 1
  have hdiag (a : Fin G.modes) : (∑ i, B a * Matrix.diagonal g a i * W i) =
      B a * g a * W a := by
    rw [Finset.sum_eq_single a]
    · rw [Matrix.diagonal_apply_eq]
    · intro i _ hi
      simp [Matrix.diagonal_apply_ne _ hi.symm]
    · simp
  simp_rw [hdiag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : physicalTorusUVIntegratedDiagonal G O j i = 0
  · simp [g, hz]
  obtain ⟨hb, hw⟩ := physicalTorusUVDualGrid_site G cut r hr
    (movingNativeChart O).shell.p hsep i (hslow i hz) b w
  change B i = -(f⁻¹ * torusFirstStepModeGauge G.twist) * (G.grid i).2 (X b) at hb
  change W i = -(f * n⁻¹) * (G.grid i).2 (-(X w)) at hw
  rw [hb, hw, show x = X b + -(X w) from by simp [x, X, m, sub_eq_add_neg], AddChar.map_add_eq_mul]
  field_simp [hf]

end TiltedIsing.Impl.RG.Packet3

