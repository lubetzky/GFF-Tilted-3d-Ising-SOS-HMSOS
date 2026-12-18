-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVAbsorbedCorrectionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSignedEmission
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridFields

/-! # The bare correction pair on the original UV patch lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvCorrection_siteGenerator_blackCoords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (x : Pt ⧸ Γ[T]) (w : Fin 2) (i : Fin G.modes) :
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let τ := G.flavorTwist (physicalNativeShellChart (movingNativeChart O))
    (C (physicalT3SiteGenerator G (movingNativeChart O)
      ((jetBlackLabel w, JetMultiIndex.zero), x))).1 i =
      finiteVolumeBBFGridBlack Γ[T] τ (w, JetMultiIndex.zero, x) (G.grid i) ∧
    (C (physicalT3SiteGenerator G (movingNativeChart O)
      ((jetWhiteLabel w, JetMultiIndex.zero), x))).1 i = 0 := by
  intro C τ
  have hb : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have fb : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have fw : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have eqMode (χ : AddChar (Pt ⧸ Γ[T]) ℂ) :
      i = G.grid.symm (w, χ) ↔ w = (G.grid i).1 ∧ χ = (G.grid i).2 := by
    rw [eq_comm, Equiv.symm_apply_eq, Prod.ext_iff]
  constructor
  · simp only [physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge, hb, fb, ite_true,
      C, map_sum, map_smul, witnessEndpoint_shellGridBlackCoords, Prod.fst_sum, Prod.smul_fst,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eqMode,
      mul_ite, mul_one, mul_zero, finiteVolumeBBFGridBlack]
    split_ifs with h
    · simp only [h, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_comm ((G.grid i).2 x) (Fintype.card (Pt ⧸ Γ[T]) : ℂ)⁻¹
    · simp [h]
  · simp only [physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      fw, hw, ite_false, C, map_sum, map_smul, witnessEndpoint_shellGridWhiteCoords,
      Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

private theorem uvCorrection_siteGenerator_whiteCoords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (x : Pt ⧸ Γ[T]) (w : Fin 2) (i : Fin G.modes) :
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let τ := G.flavorTwist (physicalNativeShellChart (movingNativeChart O))
    (C (physicalT3SiteGenerator G (movingNativeChart O)
      ((jetWhiteLabel w, JetMultiIndex.zero), x))).2 i =
      finiteVolumeBBFGridWhite Γ[T] τ (w, JetMultiIndex.zero, x) (G.grid i) ∧
    (C (physicalT3SiteGenerator G (movingNativeChart O)
      ((jetBlackLabel w, JetMultiIndex.zero), x))).2 i = 0 := by
  intro C τ
  have hb : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have fb : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have fw : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have eqMode (χ : AddChar (Pt ⧸ Γ[T]) ℂ) :
      i = G.grid.symm (w, χ) ↔ w = (G.grid i).1 ∧ χ = (G.grid i).2 := by
    rw [eq_comm, Equiv.symm_apply_eq, Prod.ext_iff]
  constructor
  · simp only [physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge, hw, fw, ite_false,
      C, map_sum, map_smul, witnessEndpoint_shellGridWhiteCoords, Prod.snd_sum, Prod.smul_snd,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eqMode,
      mul_ite, mul_one, mul_zero, finiteVolumeBBFGridWhite]
    split_ifs with h
    · simp only [h, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddChar.inv_apply']
    · simp only [h, false_and, ite_false, Finset.sum_const_zero]
  · simp only [physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      fb, hb, ite_true, C, map_sum, map_smul, witnessEndpoint_shellGridBlackCoords,
      Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- The bare torus correction uses the samples of the same cutoff-zero
symbol as the independent plane covariance. -/
theorem physicalT3_uvIntegratedDiagonal_zero_eq_planeSymbol
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (i : Fin G.modes) :
    physicalTorusUVIntegratedDiagonal G O 0 i =
      vacuumPlanarSectionDiagonal O 0 (G.grid i).1
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (G.grid i)) := rfl

private theorem uvCorrection_siteBasisBlack
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    let c (a : Fin (2 * d)) :=
      physicalT3OuterOutgoingSiteUnit T G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) (out a).2
    let x (a : Fin (2 * d)) := torusFirstStepModeQuotientEquiv T (out a).1
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let basis := Pi.basisFun ℂ (Fin (2 * d))
    let B a k := (C (f (basis a))).1 k
    let τ := G.flavorTwist O
    let gridB (a : Fin (2 * d)) (k : Fin G.modes) :=
      if (out a).2 = false then c a * finiteVolumeBBFGridBlack Γ[T] τ
        ((G.grid k).1, JetMultiIndex.zero, x a) (G.grid k) else 0
    ∀ a k, B a k = gridB a k := by
  intro c x f C basis B τ gridB a k
  have hsite (a : Fin (2 * d)) :
      f (basis a) = c a • ∑ w : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
        ((if (out a).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x a) := by
    change f ((Pi.basisFun ℂ (Fin (2 * d))) a) = _
    rw [Pi.basisFun_apply]
    exact physicalT3_outerOutgoing_basis_eq_siteGenerator G (movingNativeChart O)
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) out a
  have hcoord (w : Fin 2) :
      (C (physicalT3SiteGenerator G (movingNativeChart O)
        ((jetBlackLabel w, JetMultiIndex.zero), x a))).1 k =
        finiteVolumeBBFGridBlack Γ[T] τ (w, JetMultiIndex.zero, x a) (G.grid k) :=
    (uvCorrection_siteGenerator_blackCoords G O (x a) w k).1
  have hzero (w : Fin 2) :
      (C (physicalT3SiteGenerator G (movingNativeChart O)
        ((jetWhiteLabel w, JetMultiIndex.zero), x a))).1 k = 0 :=
    (uvCorrection_siteGenerator_blackCoords G O (x a) w k).2
  change (C (f (basis a))).1 k = _
  rw [hsite]
  simp only [map_smul, map_sum, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  cases ha : (out a).2
  · simp only [gridB, ha, ite_true, Bool.false_eq_true, ite_false, hcoord]
    congr 1
    simp only [finiteVolumeBBFGridBlack, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [gridB, ha, ite_true, Bool.true_eq_false, ite_false, hzero,
      Finset.sum_const_zero, mul_zero]

private theorem uvCorrection_siteBasisWhite
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    let c (a : Fin (2 * d)) :=
      physicalT3OuterOutgoingSiteUnit T G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) (out a).2
    let x (a : Fin (2 * d)) := torusFirstStepModeQuotientEquiv T (out a).1
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let basis := Pi.basisFun ℂ (Fin (2 * d))
    let W b k := (C (f (basis b))).2 k
    let τ := G.flavorTwist O
    let gridW (b : Fin (2 * d)) (k : Fin G.modes) :=
      if (out b).2 = true then c b * finiteVolumeBBFGridWhite Γ[T] τ
        ((G.grid k).1, JetMultiIndex.zero, x b) (G.grid k) else 0
    ∀ b k, W b k = gridW b k := by
  intro c x f C basis W τ gridW b k
  have hsite (a : Fin (2 * d)) :
      f (basis a) = c a • ∑ w : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
        ((if (out a).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x a) := by
    change f ((Pi.basisFun ℂ (Fin (2 * d))) a) = _
    rw [Pi.basisFun_apply]
    exact physicalT3_outerOutgoing_basis_eq_siteGenerator G (movingNativeChart O)
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) out a
  have hcoord (w : Fin 2) :
      (C (physicalT3SiteGenerator G (movingNativeChart O)
        ((jetWhiteLabel w, JetMultiIndex.zero), x b))).2 k =
        finiteVolumeBBFGridWhite Γ[T] τ (w, JetMultiIndex.zero, x b) (G.grid k) :=
    (uvCorrection_siteGenerator_whiteCoords G O (x b) w k).1
  have hzero (w : Fin 2) :
      (C (physicalT3SiteGenerator G (movingNativeChart O)
        ((jetBlackLabel w, JetMultiIndex.zero), x b))).2 k = 0 :=
    (uvCorrection_siteGenerator_whiteCoords G O (x b) w k).2
  change (C (f (basis b))).2 k = _
  rw [hsite]
  simp only [map_smul, map_sum, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  cases ha : (out b).2
  · simp only [gridW, ha, Bool.false_eq_true, ite_false, hzero,
      Finset.sum_const_zero, mul_zero]
  · simp only [gridW, ha, ite_true, hcoord]
    congr 1
    simp only [finiteVolumeBBFGridWhite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Resolve the bare correction into the two original outgoing patch
lifts and the flavour-diagonal cutoff-zero pairing. The signed colour
conversion stays on the patch lift and the inverse volume stays in the
pairing. Each lifted patch position is an independent summation slot. -/
theorem physicalT3_uvSiteCorrectionAt_zero_eq_patchPairs
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i j : Fin (Fintype.card X[T]))
    (hτ : ∀ w x, ‖G.flavorTwist O w x‖ = 1) :
    let L := physicalTorusUVSiteLift cut G.twist r out
    let c (a : Fin (2 * d)) :=
      physicalT3OuterOutgoingSiteUnit T G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) (out a).2
    let x (a : Fin (2 * d)) := torusFirstStepModeQuotientEquiv T (out a).1
    let K (a b : Fin (2 * d)) :=
      if (out a).2 = false ∧ (out b).2 = true then
        ∑ w : Fin 2, finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
          (vacuumPlanarSectionDiagonal O 0) (w, JetMultiIndex.zero, x a)
          (w, JetMultiIndex.zero, x b)
      else 0
    physicalT3UVSiteCorrectionAt G S O cut r out 0 i j =
      ∑ a, ∑ b, ((L (blackVector i)) a * c a) * K a b * ((L (whiteVector j)) b * c b) := by
  intro L c x K
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let basis := Pi.basisFun ℂ (Fin (2 * d))
  let B a k := (C (f (basis a))).1 k
  let W b k := (C (f (basis b))).2 k
  have expand (u : GeneratorSpace d) : u = ∑ a, u a • basis a :=
    (basis.sum_repr u).symm
  have hB (u : GeneratorSpace d) (k : Fin G.modes) :
      (C (f u)).1 k = ∑ a, u a * B a k := by
    conv_lhs => rw [expand u]
    simp only [B, map_sum, map_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hW (u : GeneratorSpace d) (k : Fin G.modes) :
      (C (f u)).2 k = ∑ b, u b * W b k := by
    conv_lhs => rw [expand u]
    simp only [W, map_sum, map_smul, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  let τ := G.flavorTwist O
  let gridB (a : Fin (2 * d)) (k : Fin G.modes) :=
      if (out a).2 = false then c a * finiteVolumeBBFGridBlack Γ[T] τ
        ((G.grid k).1, JetMultiIndex.zero, x a) (G.grid k) else 0
  let gridW (b : Fin (2 * d)) (k : Fin G.modes) :=
      if (out b).2 = true then c b * finiteVolumeBBFGridWhite Γ[T] τ
        ((G.grid k).1, JetMultiIndex.zero, x b) (G.grid k) else 0
  have hb (a) (k) : B a k = gridB a k := uvCorrection_siteBasisBlack G O cut r out a k
  have hw (b) (k) : W b k = gridW b k := uvCorrection_siteBasisWhite G O cut r out b k
  let D := physicalTorusUVIntegratedDiagonal G O (0 : Fin 2)
  have hp (a b : Fin (2 * d)) : (∑ k, B a k * D k * W b k) = c a * K a b * c b := by
    simp_rw [hb, hw]
    by_cases ha : (out a).2 = false
    · by_cases h' : (out b).2 = true
      · simp only [K, ha, h', and_self, ite_true, gridB, gridW]
        have hsum :
            (∑ w : Fin 2, finiteVolumeBBFGridPairing Γ[T] τ (vacuumPlanarSectionDiagonal O 0)
              (w, JetMultiIndex.zero, x a) (w, JetMultiIndex.zero, x b)) =
            ∑ k, finiteVolumeBBFGridBlack Γ[T] τ ((G.grid k).1, JetMultiIndex.zero, x a) (G.grid k) *
              D k * finiteVolumeBBFGridWhite Γ[T] τ ((G.grid k).1, JetMultiIndex.zero, x b)
                (G.grid k) := by
          simp_rw [finiteVolumeBBFGridPairing_eq_sum Γ[T] τ hτ, ← G.grid.sum_comp]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          simp only [finiteVolumeBBFGridBlack, finiteVolumeBBFGridWhite,
            mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp only [D, physicalT3_uvIntegratedDiagonal_zero_eq_planeSymbol, τ]
        change _ = c a * (∑ w : Fin 2, finiteVolumeBBFGridPairing Γ[T] τ _
          (w, JetMultiIndex.zero, x a) (w, JetMultiIndex.zero, x b)) * c b
        rw [hsum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      · simp [K, gridW, h']
    · simp [K, gridB, ha]
  rw [physicalT3_uvSiteCorrectionAt_zero_apply]
  change (∑ k, (C (f (L (blackVector i)))).1 k * D k * (C (f (L (whiteVector j)))).2 k) = _
  simp_rw [hB, hW, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = L (blackVector i) a * (∑ k, B a k * D k * W b k) * L (whiteVector j) b := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by rw [hp]; ring

/-- The contracted patch field has the same signed outgoing image
expansion as any of the four surviving fields, before projection. -/
theorem physicalT3_uvSiteCorrection_patchLeg_hasSum
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card X[T]) × Fin 2) (j : Fin (2 * d)) (x z : HexCoord)
    (hx : (x : X[T]) = rgBerezinCoordinateIndex T p.1)
    (hz : quotientHex (rgPeriodLattice T.basis) (z, (out j).2) = out j) :
    let unit := physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) (out j).2
    let L := physicalTorusUVSiteLift cut y r out
    HasSum (fun γ : Γ[T] => unit *
        physicalTorusOuterOutgoingImage cut y r p.2 x (z, (out j).2) γ)
      (unit * L (physicalTorusOuterWordVector p) j) := by
  intro unit L
  have hv : L (physicalTorusOuterWordVector p) =
      (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out p).2 := by
    rcases p with ⟨i, c⟩
    let n := Fintype.card X[T]
    fin_cases c
    · have h : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
        rw [Pi.basisFun_apply]
        rfl
      change L (whiteVector i) = _
      rw [h, show L = physicalTorusUVSiteLift cut y r out from rfl,
        physicalTorusUVSiteLift, Module.Basis.constr_basis]
      simp [← show n = Fintype.card X[T] from rfl]
    · have h : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
        rw [Pi.basisFun_apply]
        rfl
      change L (blackVector i) = _
      rw [h, show L = physicalTorusUVSiteLift cut y r out from rfl,
        physicalTorusUVSiteLift, Module.Basis.constr_basis]
      simp
  rw [hv]
  exact (physicalTorusOuterOutgoingImage_hasSum cut y r out p j x (z, (out j).2) hx hz).2.mul_left unit

end TiltedIsing.Impl.RG.Packet3
