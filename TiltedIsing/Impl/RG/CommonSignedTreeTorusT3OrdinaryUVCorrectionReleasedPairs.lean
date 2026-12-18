-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCovarianceFourierPower
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSignedEmission
import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridFields

/-! # Released physical patch pairs at every compensator order -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The same compensated grid pairing at two original patch sites, summed over flavour.
One inverse volume belongs to the black grid substitution. -/
@[expose] noncomputable def uvTaggedReleasedPairing
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (k : ℕ) (x y : Q[T]) : ℂ :=
  ∑ u : Fin G.modes,
    finiteVolumeBBFGridBlack Γ[T] (G.flavorTwist O)
      ((G.grid u).1, JetMultiIndex.zero, x) (G.grid u) *
    (physicalTorusUVIntegratedDiagonal G O 0 u * uvTaggedLinkPower G S O k u) *
    finiteVolumeBBFGridWhite Γ[T] (G.flavorTwist O)
      ((G.grid u).1, JetMultiIndex.zero, y) (G.grid u)

/-- The two original outgoing slots and their independent images, in black-white order. -/
abbrev UVTaggedReleasedPairAddress (T : RGTorusShape) (d : ℕ) :=
  (Fin (2 * d) × Γ[T]) × (Fin (2 * d) × Γ[T])

/-- The order-`k` correction at two independently released patch addresses.
The sign and field units come from the original outgoing lines. -/
@[expose] noncomputable def uvTaggedReleasedPairRow
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) (i j : Fin (Fintype.card X[T])) (k : ℕ)
    (p : UVTaggedReleasedPairAddress T d) : ℂ :=
  let a := out p.1.1
  let b := out p.2.1
  let q := torusFirstStepModeQuotientEquiv T
  if a.2 = false ∧ b.2 = true then
    physicalT3OuterSiteLine cut G.twist r 1 (o (rgBerezinCoordinateIndex T i)) (o a.1) p.1.2 *
      uvTaggedReleasedPairing G S O k (q a.1) (q b.1) *
      physicalT3OuterSiteLine cut G.twist r 0 (o (rgBerezinCoordinateIndex T j)) (o b.1) p.2.2
  else 0

private theorem uvTaggedPatchSiteCoords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (b : Bool) (x : Q[T]) (u : Fin G.modes) :
    let C := torusFirstStepGeneratorColorEquiv G.modes
    let v := ∑ w : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
      ((if b then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x)
    let τ := G.flavorTwist O
    (C v).1 u = (if b = false then
      finiteVolumeBBFGridBlack Γ[T] τ ((G.grid u).1, JetMultiIndex.zero, x) (G.grid u) else 0) ∧
    (C v).2 u = (if b = true then
      finiteVolumeBBFGridWhite Γ[T] τ ((G.grid u).1, JetMultiIndex.zero, x) (G.grid u) else 0) := by
  intro C v τ
  have hb (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw (w : Fin 2) : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have fb (w : Fin 2) : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have fw (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have eqMode (w : Fin 2) (χ : AddChar Q[T] ℂ) :
      u = G.grid.symm (w, χ) ↔ (G.grid u).1 = w ∧ (G.grid u).2 = χ := by
    rw [← G.grid.apply_eq_iff_eq, Equiv.apply_symm_apply, Prod.ext_iff]
  have gridSum (g : AddChar Q[T] ℂ → ℂ) :
      (∑ w : Fin 2, ∑ χ : AddChar Q[T] ℂ,
        if (G.grid u).1 = w ∧ (G.grid u).2 = χ then g χ else 0) = g (G.grid u).2 := by
    rw [Finset.sum_eq_single (G.grid u).1]
    · simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  cases b <;>
    simp only [v, C, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge, hb, hw, fb, fw,
      map_sum, map_smul, witnessEndpoint_shellGridBlackCoords, witnessEndpoint_shellGridWhiteCoords,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      smul_zero, Finset.sum_const_zero, Pi.zero_apply, and_true, true_and,
      smul_eq_mul, Pi.single_apply, eqMode, mul_ite, mul_one, mul_zero,
      finiteVolumeBBFGridBlack, finiteVolumeBBFGridWhite]
  · rw [gridSum, mul_comm]
  · simpa only [AddChar.inv_apply'] using gridSum (fun χ => (χ x)⁻¹)

private theorem uvTagged_complex_hasSum_prod
    {I J : Type*} {f : I → ℂ} {g : J → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : I × J => f p.1 * g p.2) (a * b) := by
  apply hf.mul hg
  exact ((summable_prod_of_nonneg (fun p : I × J =>
    norm_nonneg (f p.1 * g p.2))).mpr ⟨fun i => by
      simpa only [norm_mul] using hg.summable.norm.mul_left ‖f i‖,
      by simp only [norm_mul, tsum_mul_left]; exact hf.summable.norm.mul_right _⟩).of_norm

/-- At fixed original fast sites, the native covariance coefficient is the
bare fast coefficient and the absolute sum of the two independently
released patch lines. Both original patch colours are checked before
the lower pairing is evaluated. -/
theorem uvTaggedNativeCovarianceJet_coeff_eq_releasedPairs
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (i j : Fin (Fintype.card X[T])) {n k : ℕ} (hk : k ≤ n) :
    let base := if k = 0 then witnessMovingPhysicalSiteCovariance
      T S.family S.member G.twist i j else 0
    let row := uvTaggedReleasedPairRow G S O cut r out o i j k
    HasSum row ((uvTaggedNativeCovarianceJet G S O cut r out n i j).coeff k - base) ∧
      Summable (fun p => ‖row p‖) := by
  intro base row
  let L := physicalTorusUVSiteLift cut G.twist r out
  let q := torusFirstStepModeQuotientEquiv T
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist rB rW out G.grid (movingNativeChart O).shell.p)
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let D (u : Fin G.modes) := physicalTorusUVIntegratedDiagonal G O 0 u * uvTaggedLinkPower G S O k u
  let B a u := (C (f (Pi.single a 1))).1 u
  let W a u := (C (f (Pi.single a 1))).2 u
  let unit (a : Fin (2 * d)) := physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out a).2
  let x (a : Fin (2 * d)) := q (out a).1
  let K (a b : Fin (2 * d)) := if (out a).2 = false ∧ (out b).2 = true then
    uvTaggedReleasedPairing G S O k (x a) (x b) else 0
  have hK (a b : Fin (2 * d)) :
      (∑ u, B a u * D u * W b u) = unit a * K a b * unit b := by
    let v (a : Fin (2 * d)) := ∑ w : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
      ((if (out a).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x a)
    have hv (a : Fin (2 * d)) : f (Pi.single a 1) = unit a • v a :=
      physicalT3_outerOutgoing_basis_eq_siteGenerator G (movingNativeChart O) rB rW out a
    have hB (u : Fin G.modes) : B a u = unit a *
        (if (out a).2 = false then finiteVolumeBBFGridBlack Γ[T] (G.flavorTwist O)
          ((G.grid u).1, JetMultiIndex.zero, x a) (G.grid u) else 0) := by
      simp only [B, hv, map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      exact congrArg (unit a * ·) (uvTaggedPatchSiteCoords G O (out a).2 (x a) u).1
    have hW (u : Fin G.modes) : W b u = unit b *
        (if (out b).2 = true then finiteVolumeBBFGridWhite Γ[T] (G.flavorTwist O)
          ((G.grid u).1, JetMultiIndex.zero, x b) (G.grid u) else 0) := by
      simp only [W, hv, map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      exact congrArg (unit b * ·) (uvTaggedPatchSiteCoords G O (out b).2 (x b) u).2
    simp_rw [hB, hW]
    by_cases hb : (out a).2 = false <;> by_cases hw : (out b).2 = true
    · simp only [hb, hw, and_self, ite_true, K, uvTaggedReleasedPairing, D, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ac_rfl
    · simp [K, hb, hw]
    · simp [K, hb]
    · simp [K, hb]
  have expand (v : GeneratorSpace d) :
      v = ∑ a : Fin (2 * d), v a • (Pi.single a 1 : GeneratorSpace d) := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      ((Pi.basisFun ℂ (Fin (2 * d))).sum_repr v).symm
  have hblack (v : GeneratorSpace d) (u : Fin G.modes) :
      (C (f v)).1 u = ∑ a, v a * B a u := by
    conv_lhs => rw [expand v]
    simp only [B, map_sum, map_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hwhite (v : GeneratorSpace d) (u : Fin G.modes) :
      (C (f v)).2 u = ∑ b, v b * W b u := by
    conv_lhs => rw [expand v]
    simp only [W, map_sum, map_smul, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hentry : (uvTaggedNativeCovarianceJet G S O cut r out n i j).coeff k - base =
      ∑ a, ∑ b, (unit a * L (blackVector i) a) * K a b * (unit b * L (whiteVector j) b) := by
    rw [uvTaggedNativeCovarianceJet, uvCompensatorJet_coeff _ _ hk, add_sub_cancel_left]
    calc
      _ = ∑ u, (C (f (L (blackVector i)))).1 u * D u * (C (f (L (whiteVector j)))).2 u := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp only [D, C, f, L, rB, rW, LinearMap.comp_apply]
        ac_rfl
      _ = _ := by
        simp_rw [hblack, hwhite, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        calc
          _ = L (blackVector i) a * (∑ u, B a u * D u * W b u) * L (whiteVector j) b := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by dsimp only [D]; ac_rfl
          _ = _ := by rw [hK]; ac_rfl
  let line (p : Fin (Fintype.card X[T]) × Fin 2) (a : Fin (2 * d)) (γ : Γ[T]) :=
    unit a * physicalTorusOuterOutgoingImage cut G.twist r p.2
      (o (rgBerezinCoordinateIndex T p.1)) (o (out a).1, (out a).2) γ
  have hline (p : Fin (Fintype.card X[T]) × Fin 2) (a : Fin (2 * d)) :
      HasSum (line p a) (unit a * L (physicalTorusOuterWordVector p) a) := by
    rw [show L (physicalTorusOuterWordVector p) =
      (torusFirstTreesPhysicalSiteVector T cut G.twist rB rW out p).2 from
        outerSiteLift_wordVector cut G.twist r out p]
    exact ((physicalTorusOuterOutgoingImage_hasSum cut G.twist r out p a
      (o _) (o _, (out a).2) (ho _) (Prod.ext (ho _) rfl)).2.mul_left (unit a))
  let e : ((Fin (2 * d) × Fin (2 * d)) × (Γ[T] × Γ[T])) ≃ UVTaggedReleasedPairAddress T d :=
    Equiv.prodProdProdComm _ _ _ _
  have hfiber (p : Fin (2 * d) × Fin (2 * d)) :
      HasSum (fun γ => row (e (p, γ)))
        ((unit p.1 * L (blackVector i) p.1) * K p.1 p.2 * (unit p.2 * L (whiteVector j) p.2)) := by
    have hb := hline (i, 1) p.1
    have hw := hline (j, 0) p.2
    have h := uvTagged_complex_hasSum_prod (hb.mul_right (K p.1 p.2)) hw
    simp only [physicalTorusOuterWordVector, one_ne_zero, ite_false, ite_true] at h
    refine h.congr_fun fun γ => ?_
    change _ = (line (i, 1) p.1 γ.1 * K p.1 p.2) * line (j, 0) p.2 γ.2
    by_cases hcol : (out p.1).2 = false ∧ (out p.2).2 = true
    · simp only [row, e, Equiv.prodProdProdComm_apply, uvTaggedReleasedPairRow, K, hcol,
        x, q, line, physicalT3OuterSiteLine, unit, rB, rW, one_ne_zero,
        decide_false, decide_true, true_and, ite_true]
    · simp only [row, e, Equiv.prodProdProdComm_apply, uvTaggedReleasedPairRow, K, hcol, ite_false,
        mul_zero, zero_mul]
  have hnorm : Summable (fun p => ‖row (e p)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun p => (hfiber p).summable.norm, Summable.of_finite⟩
  refine ⟨e.hasSum_iff.mp (hnorm.of_norm.hasSum_iff.mpr ?_), e.summable_iff.mp hnorm⟩
  rw [hnorm.of_norm.tsum_prod, tsum_fintype, Fintype.sum_prod_type, hentry]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (hfiber (a, b)).tsum_eq

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
