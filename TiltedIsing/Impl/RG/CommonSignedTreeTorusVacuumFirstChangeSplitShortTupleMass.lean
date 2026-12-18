-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortPatchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortMarkCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportProducts
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # Sum the short matched rows at one actual endpoint tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

private theorem norm_physicalVacuumOrderSign
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (m : ℕ) (i : PhysicalTorusOuterHistory J k 0) :
    ‖physicalVacuumOrderSign m i‖ = (m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let h := i.2.2.2.1.val
  let out := i.2.2.2.2
  let L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace 0 := 0
  let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role i.2.1.property
  have hExt := vacuumPlanar_exteriorFactor_eq_one ext out (vacuumPlanar_external_eq_zero i.2)
  have hs : ‖f.wickSign‖ = 1 := by
    obtain ⟨s, he⟩ := f.wickSign_is_unit_sign
    rw [he, firstTree_unitSign_norm]
  change ‖(m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign *
    (contractionHistorySign h : ℂ) * (∏ j, ext j (out j)) *
    (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (out j) 1))‖ = _
  rw [mul_assoc _ (∏ j, ext j (out j)), hExt, mul_one]
  simp only [norm_mul, hs, firstTree_unitSign_norm, mul_one, norm_inv, Complex.norm_natCast]

private theorem shortTuple_price_rearrange (d A L J t G p : ℝ) :
    d * (A * L) * ((J * t) * (G * p)) = (d * A * J) * (t * G) * p * L := by ring

/-- On each original endpoint tuple, sum short contractions and their
marks against the rooted support products. The reserved pressure
price includes one exponential per endpoint to pay for the marks.
The original connected-order and source factorials stay explicit. -/
theorem physicalVacuumRegularShort_tupleMass_mul_patch_le_of_stencilMass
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
    (j : Fin 2) (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) :
    let ref := vacuumRegularLiftReference D T hT e owner p
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (ref.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (ref.endpoint v) (ref.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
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
    let history (h : VacuumTorusTupleHistory p.val) : VacuumRegularAllocatedHistory D T (k := k+1) e :=
      ⟨owner,p,h⟩
    let sumMarks (h : VacuumTorusTupleHistory p.val) : ℝ :=
      let a := history h
      if a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4 then
        ∑' c, ‖physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT) c‖
      else 0
    let amp v := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (p.val v)) 0
    let price := 4*Real.exp 4
    let cost v := Real.exp (3*η*((patch v).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v).2.2.Residual)
    let pref := (m+1).factorial
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      ((pref : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) *
      (η⁻¹ + 2*(M*price)/η^2)
    let line x y := ENNReal.ofReal price * (2*vacuumShortSupportLine T mass x y)
    let support v := torusFirstTreesInputSupport (p.val v)
    ENNReal.ofReal ((∑' h, sumMarks h) * Kdet) ≤
      ENNReal.ofReal scale * (∏ v, ENNReal.ofReal (cost v)) *
        ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
          ∏ l : Fin k, firstTreeSupportEdge line (support (firstTreeLabelledParent S l)) (support l.succ) := by
  intro ref patch patchT Kdet C mass symbol χs hSpec hRest hf hM hImg history sumMarks amp price cost pref scale line support
  let words := physicalTorusOuterWords p.val
  let a := firstTreeInputWordFamily words
  let label := firstTreeInputSlotLabel words
  let colour t := (label t).2 != 0
  let x t := rgBerezinCoordinateIndex T (label t).1
  let K : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i j =>
    (vacuumShortQuotientLine T mass (x i) (x j) : ℂ)
  let price₀ x y := vacuumShortSupportLine T mass x y
  let c := scale * (∏ v, cost v) * price^k
  have hmass (x : HexCoord) : 0 ≤ mass x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ c := by dsimp only [c,scale,cost,price]; positivity
  by_cases hA : Nonempty (VacuumTorusTupleHistory p.val)
  swap
  · let noHistory : IsEmpty (VacuumTorusTupleHistory p.val) := not_nonempty_iff.mp hA
    simp
  obtain ⟨h₀⟩ := hA
  have hSym (x y) : price₀ x y = price₀ y x := by
    unfold price₀ vacuumShortSupportLine
    rw [add_comm]
  have hrow := vacuumShort_historyMass_le_supportProducts a colour K support price₀ hSym h₀ c hc
    (fun h => sumMarks h * Kdet)
  have hPoint (h : VacuumTorusTupleHistory p.val) :
      let role := firstTreeChoiceRole colour h.1.val
      let B := firstTreeRoleBlackSlot role h.1.property
      let W := firstTreeRoleWhiteSlot role h.1.property
      sumMarks h * Kdet ≤ c * ‖contractionCovarianceProduct (K.submatrix B W) h.2.2.1.val‖ := by
    as_aux_lemma =>
      intro role B W
      let z := history h
      let u := z.shortestLift hT
      by_cases hs : z.treeLength hT u < vacuumTreeSystole T / 4
      · let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h.1.property)
        let i := z.outer
        let X := vacuumRegularReferenceSlot z ref
        let posB b := X (B b) + (u.val.1 (f.blackVertex b)).val
        let posW w := X (W w) + (u.val.1 (f.whiteVertex w)).val
        have hx (q : Fin (Fintype.card (FirstTreeInputSlot words))) :
            ((X q + (u.val.1 ((firstTreeInputSlotEnum words) q).1).val : HexCoord) :
              HexCoord ⧸ rgPeriodLattice T.basis) = x q :=
          (((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
            i ref.endpoint ref.embedded ref.projects).choose_spec u.val.1).1 q).1
        have hC (b w : Fin (firstTreeRoleCount role .fastBlack)) :
            HasSum (physicalVacuumNativeSiteImage S O j (posB b) (posW w)) (C (label (B b)).1 (label (W w)).1) :=
          hImg _ _ _ _ (hx (B b)) (hx (W w))
        have hshort := physicalVacuumRegularShortTreeRow_mass_mul_patch_le_of_stencilMass D β ξ hT G cut S O
          weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j z u L Pmatch fat hy₀ hy₁ hy₂
          hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ hs hSpec hRest hf hM hC
        let tree := h.2.1.val
        let hist := h.2.2.1.val
        let q := firstTreeRoleCount role .fastBlack
        let qline (l : Fin tree.toList.length) :=
          vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
            (torusFirstStepModeCoordinates (posB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
              torusFirstStepModeCoordinates (posW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
        have hprod : (∏ l, qline l) = ‖contractionCovarianceProduct (K.submatrix B W) hist‖ := by
          rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
          apply Finset.prod_congr rfl
          intro l _
          let b := jetKernelOneStepHistoryBlackEmbedding hist l
          let w := jetKernelOneStepHistoryWhiteEmbedding hist l
          change qline l = ‖(vacuumShortQuotientLine T mass (x (B b)) (x (W w)) : ℂ)‖
          have hpos : 0 ≤ vacuumShortQuotientLine T mass (x (B b)) (x (W w)) :=
            tsum_nonneg (fun _ => hmass _)
          rw [Complex.norm_real, Real.norm_of_nonneg hpos]
          exact z.shortLineMajorant_eq_quotient hT u mass (B b) (W w)
        have hq : (q : ℝ) = ∑ v, ((patch v).1 : ℝ) := by
          obtain ⟨eB,_,_,_⟩ := physicalVacuumFirstChange_regularPairedSlots hT z L Pmatch fat
          have he := Fintype.card_congr eB
          simp only [Fintype.card_fin, Fintype.card_sigma] at he
          exact_mod_cast he
        have hlen : tree.toList.length = k := wickSpanningTrees_toList_length _ h.2.1.property
        have htq : tree.toList.length ≤ q := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
            (jetKernelOneStepHistoryBlackEmbedding hist)
            (jetKernelOneStepHistoryBlackEmbedding hist).injective
        have hcount := vacuumShortMarkCount_le_exp q tree.toList.length htq hη (mul_nonneg hM₀ (by positivity : 0 ≤ price))
        have heCost :
            Real.exp (η*q) * (Real.exp (2*η*q) *
              (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(∑ v, Fintype.card (patch v).2.2.Residual)) =
            ∏ v, cost v := by
          rw [← mul_assoc, ← Real.exp_add, show η*(q : ℝ) + 2*η*q = 3*η*q by ring, hq,
            Finset.mul_sum, Real.exp_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        have hz : sumMarks h =
            ∑' c, ‖physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j z u c‖ :=
          ite_eq_left hs
        rw [hz]
        let d₀ := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4))
        let A := ‖physicalVacuumOrderSign (m+1) i * ∏ v, amp v‖
        let J := η⁻¹ + 2*(M*price)/η^2
        let G₀ := Real.exp (2*η*q) *
          (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(∑ v, Fintype.card (patch v).2.2.Residual)
        let L₀ := ∏ l, qline l
        have hqline (l : Fin tree.toList.length) : 0 ≤ qline l := tsum_nonneg fun _ => hmass _
        have hfactor : 0 ≤ d₀ * (A * L₀) :=
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun l _ => hqline l))
        have hP : 0 ≤ G₀ * price^tree.toList.length := by dsimp only [G₀,price]; positivity
        have hAmp : A = ((pref : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) := by
          unfold A pref
          rw [norm_mul, norm_physicalVacuumOrderSign, norm_prod] <;> rfl
        calc
          _ ≤ d₀ * (A * L₀) *
              (((tree.toList.length : ℝ) + ((q-tree.toList.length : ℕ) : ℝ)^2 * (M * price)) *
                (G₀ * price^tree.toList.length)) := hshort.2
          _ ≤ d₀ * (A * L₀) * ((J * Real.exp (η*q)) * (G₀ * price^tree.toList.length)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount hP) hfactor
          _ = (d₀*A*J) * (Real.exp (η*q)*G₀) * price^tree.toList.length * L₀ :=
            shortTuple_price_rearrange _ _ _ _ _ _ _
          _ = _ := by
            have hG' : Real.exp (η*q)*G₀ = ∏ v, cost v := heCost
            have hL' : L₀ = ‖contractionCovarianceProduct (K.submatrix B W) hist‖ := hprod
            have hScale : d₀ * A * J = scale := congrArg (fun x : ℝ => d₀ * x * J) hAmp
            have hPrice : price^tree.toList.length = price^k := congrArg (fun n : ℕ => price^n) hlen
            have hFirst := congrArg₂ (fun x y : ℝ => x*y) hScale hG'
            have hSecond := congrArg₂ (fun x y : ℝ => x*y) hFirst hPrice
            exact congrArg₂ (fun x y : ℝ => x*y) hSecond hL'
      · have he : sumMarks h = 0 := ite_eq_right hs
        calc
          _ = 0 := (congrArg (fun x : ℝ => x*Kdet) he).trans (zero_mul Kdet)
          _ ≤ _ := mul_nonneg hc (norm_nonneg _)
  have hEnds := vacuumShort_orientedEndpointWeight_le_support p.val mass hmass
    ⟨firstTreeRoleBlackSlot _ h₀.1.property, firstTreeRoleBlackSlot_injective _ _⟩
    ⟨firstTreeRoleWhiteSlot _ h₀.1.property, firstTreeRoleWhiteSlot_injective _ _⟩
  have h := hrow hPoint hEnds
  rw [tsum_mul_right] at h
  refine h.trans_eq ?_
  have heLine (x y : Finset _) :
      firstTreeSupportEdge line x y = ENNReal.ofReal price *
        firstTreeSupportEdge (fun x y => 2*price₀ x y) x y := by
    unfold firstTreeSupportEdge
    simp only [line, price₀, Finset.mul_sum]
  simp_rw [heLine, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_pow (by dsimp [price]; positivity),
    ← ENNReal.ofReal_prod_of_nonneg (fun v _ => by dsimp [cost]; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hScale₀ : 0 ≤ scale * ∏ i, cost i := by dsimp only [scale,cost,price]; positivity
  rw [show c = (scale * ∏ i, cost i) * price^k from rfl, ENNReal.ofReal_mul hScale₀]

end TiltedIsing.Impl.RG.Packet3

