-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortPatchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportProducts
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortMarkCount
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceFibre
import Mathlib.Tactic

/-! # A common short-mark bound for each labelled external assignment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical InnerProductSpace

/-- The norm of the field sign keeps both factorials and the complete
emitted assignment. The two other sign factors have unit norm. -/
theorem physicalTorusFieldOrderSign_norm
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (m : ℕ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (out : Finset (Fin (2*n))) (i : PhysicalTorusOuterHistory J k n) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
    let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role i.2.1.property
    let b := i.2.2.2.2
    ‖physicalTorusFieldOrderSign m L out i‖ =
      ((m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) *
      ‖(∏ l, ext l (b l)) * (monomialBasis n).coord out
          (ExteriorAlgebra.ιMulti ℂ _ (fun l => Pi.single (b l) 1))‖ := by
  intro word label role ext b
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  have hs : ‖f.wickSign‖ = 1 := by
    obtain ⟨s,he⟩ := f.wickSign_is_unit_sign
    rw [he, firstTree_unitSign_norm]
  change ‖(m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
    (contractionHistorySign i.2.2.2.1.val : ℂ) * (∏ j, ext j (b j)) *
    (monomialBasis n).coord out (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (b j) 1))‖ = _
  simp only [norm_mul, hs, firstTree_unitSign_norm, mul_one, one_mul, norm_inv,
    Complex.norm_natCast, mul_assoc]

private theorem shortMarkPrice_le
    {η mark G price : ℝ} {q pairs k n : ℕ}
    (hη : 0 ≤ η) (hmark : 0 ≤ mark) (hG : 0 ≤ G) (hprice : 1 ≤ price)
    (hpq : q ≤ pairs) (hd : pairs-q ≤ n) :
    mark * Real.exp (η*q) * (Real.exp (2*η*pairs) * G * price^(pairs-q+k)) ≤
      mark * (Real.exp (3*η*pairs) * G) * price^k * price^n := by
  have hp : 0 ≤ price := zero_le_one.trans hprice
  have hExp : Real.exp (η*q) ≤ Real.exp (η*pairs) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hpq) hη)
  calc
    _ ≤ mark * Real.exp (η*pairs) * (Real.exp (2*η*pairs) * G * price^(pairs-q+k)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hmark)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hG) (pow_nonneg hp _))
    _ = mark * (Real.exp (3*η*pairs) * G) * price^k * price^(pairs-q) := by
      have he : Real.exp (η*pairs) * Real.exp (2*η*pairs) = Real.exp (3*η*pairs) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [pow_add, ← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hprice hd) (by positivity)

private theorem shortMarkPrice_rearrange (d A c J G p pn : ℝ) :
    d * (A * c) * (J * G * p * pn) = c * (d * J * G * p) * (A * pn) := by ring

/-- At a fixed history the marked short sum is dominated by the
quotient selected-line product. A factor from each emitted slot
covers the extra patch price. The short test is applied to the
original tree, including the endpoint supports. -/
theorem physicalFieldRegularShort_assignmentMass_le_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (out : Finset (Fin (2*G.modes)))
    (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ)
    :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let u := a.shortestLift hT
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let Lret := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight μ d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let x t := rgBerezinCoordinateIndex T (slots t).1
    let cov : Matrix _ _ ℂ := fun b w => (vacuumShortQuotientLine T mass (x (bs b)) (x (ws w)) : ℂ)
    let ref := vacuumRegularLiftReference D T hT e a.1 a.2.1
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (ref.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (ref.endpoint v) (ref.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let pairs := ∑ v, (patch v).1
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (x z : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      HasSum (physicalVacuumNativeSiteImage S O j x z) (C i k)) →
    let price := 4 * Real.exp 4
    let cap := (Real.exp (3*η*pairs) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing)
    let decay := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let mark := η⁻¹ + 2*(M*price)/η^2
    let row := physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j out a u
    ((if a.treeLength hT u < vacuumTreeSystole T / 4 then ∑' z, ‖row z‖ else 0) * Kdet) ≤
      ‖contractionCovarianceProduct cov hist‖ * (decay * mark * cap * price^k) *
        (‖physicalTorusFieldOrderSign (m+1) Lret out i * ∏ v, alloc v‖ * price^out.card) := by
  intro i word slots role bs ws tree hist u C Lret alloc mass x cov ref patch patchT Kdet pairs
    missing symbol χs hSpec hRest hf hM hImg price cap decay mark row
  have hprice : 1 ≤ price := by
    dsimp only [price]
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  have hmark : 0 ≤ mark := by dsimp only [mark]; positivity
  have hmass (x : HexCoord) : 0 ≤ mass x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  by_cases hshort : a.treeLength hT u < vacuumTreeSystole T / 4
  · rw [if_pos hshort]
    let q := firstTreeRoleCount role .fastBlack
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let xB b := a.referenceSlot hT (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := a.referenceSlot hT (ws w) + (u.val.1 (f.whiteVertex w)).val
    have hposB b : (xB b : HexCoord ⧸ rgPeriodLattice T.basis) = x (bs b) :=
      (a.liftedSlot_spec hT u (bs b)).1
    have hposW w : (xW w : HexCoord ⧸ rgPeriodLattice T.basis) = x (ws w) :=
      (a.liftedSlot_spec hT u (ws w)).1
    have hC (b w : Fin q) : HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w))
        (C (slots (bs b)).1 (slots (ws w)).1) :=
      hImg _ _ _ _ (hposB b) (hposW w)
    obtain ⟨hdegree,_,hrow⟩ := physicalFieldRegularShortTreeRow_mass_mul_patch_le_of_stencilMass
      D β ξ hT G cut S O weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j out a u L
      Pmatch fat hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ hshort hSpec hRest hf hM hC
    let n := firstTreeRoleCount role .external
    let v := Lret ∘ physicalTorusOuterWordVector ∘ slots ∘ firstTreeRoleExternalSlot role i.2.1.property
    let A := ‖physicalTorusFieldOrderSign (m+1) Lret out i * ∏ u, alloc u‖
    by_cases he : n = out.card
    swap
    · have hz : A = 0 := by
        unfold A
        rw [norm_mul, physicalTorusFieldOrderSign_norm]
        have hz := physicalFieldBare_emittedAssignment_eq_zero_of_degree_ne v i.2.2.2.2 out he
        change ((↑(m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹) *
          ‖(∏ l, v l (i.2.2.2.2 l)) * (monomialBasis G.modes).coord out
            (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
              (fun l => Pi.single (i.2.2.2.2 l) 1))‖ *
              ‖∏ u, alloc u‖ = 0
        simp only [hz,norm_zero,mul_zero,zero_mul]
      refine hrow.trans ?_
      change decay * (A * _) * _ ≤ _ * (A * _)
      simp only [hz,zero_mul,mul_zero,le_refl]
    have hlen : tree.toList.length = k := wickSpanningTrees_toList_length _ i.2.2.1.property
    have htq : tree.toList.length ≤ q := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (jetKernelOneStepHistoryBlackEmbedding hist)
        (jetKernelOneStepHistoryBlackEmbedding hist).injective
    have hpq : q ≤ pairs := by
      obtain ⟨B,_,_,_,_⟩ := physicalField_regularPairedSlots_embed_in_patch hT a L Pmatch fat
      simpa only [Fintype.card_fin, Fintype.card_sigma, pairs, Finset.sum_congr] using
        Fintype.card_le_of_injective B B.injective
    have hDifference : pairs-q ≤ out.card := by change 2*(pairs-q) = n at hdegree; omega
    have hcount := vacuumShortMarkCount_le_exp q tree.toList.length htq hη
      (mul_nonneg hM₀ (zero_le_one.trans hprice))
    let vl (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    have hv : (∏ l, vl l) = ‖contractionCovarianceProduct cov hist‖ := by
      rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
      apply Finset.prod_congr rfl
      intro l _
      let b := jetKernelOneStepHistoryBlackEmbedding hist l
      let w := jetKernelOneStepHistoryWhiteEmbedding hist l
      change vl l = ‖(vacuumShortQuotientLine T mass (x (bs b)) (x (ws w)) : ℂ)‖
      have hpos : 0 ≤ vacuumShortQuotientLine T mass (x (bs b)) (x (ws w)) :=
        tsum_nonneg (fun _ => hmass _)
      rw [Complex.norm_real, Real.norm_of_nonneg hpos]
      exact (vacuumShortQuotientLine_eq_of_positions T mass _ _ _ _
        (hposB (jetKernelOneStepHistoryBlackEmbedding hist l))
        (hposW (jetKernelOneStepHistoryWhiteEmbedding hist l))).symm
    let G₀ : ℝ := (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing
    have hP₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
    have hvl (l : a.Line) : 0 ≤ vl l := tsum_nonneg (fun _ => hmass _)
    have hcd : 0 ≤ decay * (A * (∏ l, vl l)) :=
      mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg (fun l _ => hvl l)))
    let p := Real.exp (2*η*pairs) * G₀ * price^(pairs-q+tree.toList.length)
    have hp : 0 ≤ p := mul_nonneg (mul_nonneg (Real.exp_nonneg _) hP₀)
      (pow_nonneg (zero_le_one.trans hprice) _)
    have hBound : mark * Real.exp (η*q) * p ≤ mark * cap * price^k * price^out.card := by
      unfold p
      rw [hlen]
      exact shortMarkPrice_le hη.le hmark hP₀ hprice hpq hDifference
    calc
      _ ≤ decay * (A * ∏ l, vl l) *
          (((tree.toList.length : ℝ) + ((q-tree.toList.length : ℕ) : ℝ)^2 * (M*price)) * p) :=
        hrow
      _ ≤ decay * (A * ∏ l, vl l) * (mark * cap * price^k * price^out.card) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcount hp).trans hBound) hcd
      _ = _ := by rw [hv]; exact shortMarkPrice_rearrange ..
  · rw [if_neg hshort,zero_mul]
    positivity

end TiltedIsing.Impl.RG.Packet3

