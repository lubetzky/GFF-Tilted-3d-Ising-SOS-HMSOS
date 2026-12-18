-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalRootProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import Mathlib.Tactic

/-! # Allocated principal BBF rows from their original patch prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem prod_mul_residual_le_of_patchPrices
    {ι : Type} [Fintype ι] (coeff det cost : ι → Bool → ℝ) {b K : ℝ}
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hc : ∀ i tag, 0 ≤ coeff i tag) (hd : ∀ i tag, 0 ≤ det i tag)
    (hcost : ∀ i tag, 0 ≤ cost i tag)
    (hne : ∀ i tag, coeff i tag ≠ 0 → det i tag ≠ 0)
    (hpatch : ∀ tag : ι → Bool, b * (∏ i, det i (tag i)) ≤ K * ∏ i, cost i (tag i)) :
    (∏ i, ∑ tag, coeff i tag) * b ≤
      K * ∏ i, ∑ tag, coeff i tag / det i tag * cost i tag := by
  rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro tag _
  by_cases he : ∃ i, coeff i (tag i) = 0
  · obtain ⟨i, hi⟩ := he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    exact mul_nonneg hK (Finset.prod_nonneg fun v _ =>
      mul_nonneg (div_nonneg (hc v _) (hd v _)) (hcost v _))
  · have hp (i : ι) : det i (tag i) ≠ 0 := hne i _ (fun hz => he ⟨i, hz⟩)
    let q i := coeff i (tag i) / det i (tag i)
    have hq (i : ι) : 0 ≤ q i := div_nonneg (hc i _) (hd i _)
    have heq (i : ι) : coeff i (tag i) = q i * det i (tag i) :=
      (div_mul_cancel₀ _ (hp i)).symm
    calc
      _ = (∏ i, q i) * (b * ∏ i, det i (tag i)) := by
        conv_lhs => rw [show (∏ i, coeff i (tag i)) = ∏ i, q i * det i (tag i) from
          Finset.prod_congr rfl fun i _ => heq i]
        rw [Finset.prod_mul_distrib]
        ac_rfl
      _ ≤ (∏ i, q i) * (K * ∏ i, cost i (tag i)) :=
        mul_le_mul_of_nonneg_left (hpatch tag) (Finset.prod_nonneg fun i _ => hq i)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        dsimp only [q]
        ac_rfl

/-- The principal pressure assertion for one original native history.
Its determinant product is over that history's own endpoint patches. -/
@[expose] noncomputable def uvPrincipalAllocatedPatchPrice
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {k : ℕ}
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (η M : ℝ)
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) 1) : Prop :=
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let tree := h.2.2.1.val
  let hist := h.2.2.2.1.val
  let residual := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist
    (C.submatrix b v)‖
  let det (i : Fin (k+1)) (tag : Bool) :=
    ‖((chart (h.1 i) tag).patchMatrix w y).det‖
  let cost (i : Fin (k+1)) (tag : Bool) :=
    Real.exp (η * (chart (h.1 i) tag).n) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
        (Fintype.card (chart (h.1 i) tag).selected.Residual)
  ∀ tag : Fin (k+1) → Bool, residual * (∏ i, det i (tag i)) ≤
    (4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) *
      ∏ i, cost i (tag i)

/-- A principal covariance may be substituted on the original native
forest without changing its selected-line product or endpoint owners.
The only geometric input is the per-history pressure inequality: its
left side uses that history's residual determinant and the complete
original patch determinants. This is the bridge from the 
PRINCIPAL-LONG row price to the rooted tuple profile. -/
theorem physicalT3_uvPrincipalAllocatedBBFFactor_norm_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {E : Finset CoefficientRgEdge}
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {k : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) 1)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0)
    (hpatch : uvPrincipalAllocatedPatchPrice C chart w G.twist η M h) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h Fin.elim0‖ ≤
      ((k+1).factorial : ℝ)⁻¹ *
        ‖contractionCovarianceProduct (C.submatrix b v) hist‖ *
          ((4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) *
            ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (h.1 i)) := by
  classical
  intro label role b v hist
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let tree := h.2.2.1.val
  let A := C.submatrix b v
  let B := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist A‖
  let K := (4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k)
  let det (i : Fin (k+1)) (tag : Bool) :=
    ‖((chart (h.1 i) tag).patchMatrix w G.twist).det‖
  let coeff (i : Fin (k+1)) (tag : Bool) :=
    vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 i)
  let cost (i : Fin (k+1)) (tag : Bool) :=
    Real.exp (η * (chart (h.1 i) tag).n) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
        (Fintype.card (chart (h.1 i) tag).selected.Residual)
  let endpoint (i : Fin (k+1)) :=
    physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E 0) (h.1 i)
  have hw : cut.cutoff.weights = w := by rw [hcut]; rfl
  have hpatch' (tag : Fin (k+1) → Bool) :
      B * (∏ i, det i (tag i)) ≤ K * ∏ i, cost i (tag i) := by
    simpa only [uvPrincipalAllocatedPatchPrice, B, K, det, cost] using hpatch tag
  have hcoeff (i : Fin (k+1)) (tag : Bool) : 0 ≤ coeff i tag := by
    unfold coeff
    cases h.1 i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hcost (i : Fin (k+1)) (tag : Bool) : 0 ≤ cost i tag := by
    dsimp only [cost]
    positivity
  have hAmp (i : Fin (k+1)) :
      ‖endpoint i‖ ≤ ∑ tag, coeff i tag := by
    dsimp only [endpoint]
    simpa only [coeff, hw] using
      physicalT3_uvAmplitude_zero_norm_le_split Q hT cut G.twist (h.1 i)
  have hmass : (∏ i, ‖endpoint i‖) * B ≤
      K * ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (h.1 i) :=
    (mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hAmp i))
      (norm_nonneg _)).trans
      (prod_mul_residual_le_of_patchPrices coeff det cost (norm_nonneg _)
        (by dsimp only [K]; positivity) hcoeff (fun _ _ => norm_nonneg _)
        hcost (fun i => hdet (h.1 i)) (fun tag => hpatch' tag))
  have hf : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := f.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm _
  have hsign : ‖(contractionHistorySign hist : ℂ)‖ = 1 := firstTree_unitSign_norm _
  have hrow :
      ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h Fin.elim0‖ =
      (((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct A hist‖) *
        ((∏ i, ‖endpoint i‖) * B) := by
    unfold physicalT3OuterAllocatedBBFFactor
    change ‖outerBBFProduct tree f.blackVertex f.whiteVertex hist
      ((Nat.factorial 0 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
        (contractionHistorySign hist : ℂ)) _ A‖ = _
    simp only [outerBBFProduct, sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil,
      sourceDirectionalDerivative, norm_mul, norm_prod, norm_inv, Complex.norm_natCast,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, hf, hsign, mul_one,
      endpoint, B]
    ac_rfl
  rw [hrow]
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

/-- Moving nonnegative selected-line weights into a contraction product. -/
private theorem uvPrincipal_norm_selectedLines_mul_weights {q k : ℕ}
    (h : ContractionHistory q k) (C : Matrix (Fin q) (Fin q) ℂ)
    (weight : Fin q → Fin q → ℝ) (hweight : ∀ i j, 0 ≤ weight i j) :
    let b l := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l)
    let v l := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l)
    (∏ l : Fin k, weight (b l) (v l)) * ‖contractionCovarianceProduct C h‖ =
      ‖contractionCovarianceProduct (fun i j => (weight i j : ℂ) * C i j) h‖ := by
  intro b v
  let L : Matrix (Fin q) (Fin q) ℂ := fun i j => (weight i j : ℂ) * C i j
  change _ = ‖contractionCovarianceProduct L h‖
  simp only [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  change _ = ‖(weight (b l) (v l) : ℂ) * C (b l) (v l)‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight _ _)]

/-- The fixed-history principal price is precisely the premise consumed
by `uvPrincipalTuple_quarticRootProfile_le_of_historyPrices`. The
conversion keeps the same selected covariance product and uses degree
four only to specialize its factorial reserve. -/
theorem uvPrincipalTuple_quartet_historyPrice_le_of_patchPrice
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {E : Finset CoefficientRgEdge}
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M α : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {k : ℕ} (p : Fin (k+1) → TorusFirstTreesInput T J[T,E])
    (h : {h : UVNativeTupleHistory p // h.degree = 4})
    (hdet : ∀ x tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag x ≠ 0 →
      ‖((chart x tag).patchMatrix w G.twist).det‖ ≠ 0)
    (hpatch : uvPrincipalAllocatedPatchPrice C chart w G.twist η M
      (h.val.assign (n := 1) (fun _ => 0))) :
    ENNReal.ofReal (h.val.selectedReserve α) *
        ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
          (Fin.elim0 : Fin 0 → E) (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ ≤
      (h.val.selectedMass α C *
        (ENNReal.ofReal ((4*Real.exp 4)^(k+2)) *
          ∏ i, ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i)))) /
        ((k+1).factorial : ℝ≥0∞) := by
  classical
  let H := h.val.assign (n := 1) (fun _ => 0)
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.1.val
  let bs := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.1.property
  let ws := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.1.property
  let hist := h.val.2.2.val
  have hdegree : physicalT3OuterEmittedDegree H = h.val.degree := by rfl
  have hdegree4 : physicalT3OuterEmittedDegree H = 4 := by
    rw [hdegree, h.property]
  have hrow := physicalT3_uvPrincipalAllocatedBBFFactor_norm_le_of_patchPrices
    Q hT cut w d hd hangle hcut G G.twist C H chart hη hM hdet hpatch
  have hbound :
      ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) H Fin.elim0‖ ≤
        ((k+1).factorial : ℝ)⁻¹ *
          ‖contractionCovarianceProduct (C.submatrix bs ws) hist‖ *
            ((4*Real.exp 4)^(physicalT3OuterEmittedDegree H / 2 + k) *
              ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i)) := hrow
  have hpower : (4*Real.exp 4)^(physicalT3OuterEmittedDegree H / 2 + k) =
      (4*Real.exp 4)^(k+2) := by
    rw [hdegree4]
    exact congrArg (fun n : ℕ => (4*Real.exp 4)^n) (by omega)
  have hbound4 := hbound
  rw [hpower] at hbound4
  have hreserve : 0 ≤ h.val.selectedReserve α := by
    unfold UVNativeTupleHistory.selectedReserve physicalFieldCoordinateLineWeight
    exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hactivity (i : Fin (k+1)) :
      0 ≤ uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i) := by
    unfold uvUnaryTorusPatchActivity
    refine Finset.sum_nonneg fun tag _ => ?_
    have hc : 0 ≤ vacuumTorusEndpointSplitMass Q hT w G.twist tag (p i) := by
      cases p i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
    have hd' : 0 ≤ ‖((chart (p i) tag).patchMatrix w G.twist).det‖ := norm_nonneg _
    positivity
  have hselected : h.val.selectedMass α C = ENNReal.ofReal
      (h.val.selectedReserve α *
        ‖contractionCovarianceProduct (C.submatrix bs ws) hist‖) := by
    let x t := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label t).1).out
    let weight t u := firstIntegrationSpatialWeight α (x t - x u +
      (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (x t - x u)).val)
    have he := uvPrincipal_norm_selectedLines_mul_weights hist (C.submatrix bs ws)
      (fun i j => weight (firstTreeRoleBlackSlot role h.val.1.property i)
        (firstTreeRoleWhiteSlot role h.val.1.property j)) (fun _ _ => Real.exp_nonneg _)
    let L : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
      (weight (firstTreeRoleBlackSlot role h.val.1.property i)
        (firstTreeRoleWhiteSlot role h.val.1.property j) : ℂ) * (C.submatrix bs ws) i j
    change ‖contractionCovarianceProduct L hist‖ₑ = _
    rw [← ofReal_norm]
    exact congrArg ENNReal.ofReal he.symm
  have hreal :
      h.val.selectedReserve α *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
            (Fin.elim0 : Fin 0 → E) H Fin.elim0‖ * ((k+1).factorial : ℝ) ≤
        h.val.selectedReserve α *
          ‖contractionCovarianceProduct (C.submatrix bs ws) hist‖ *
            ((4*Real.exp 4)^(k+2) *
              ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i)) := by
    have h₁ := mul_le_mul_of_nonneg_left hbound4 hreserve
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ ((k+1).factorial : ℝ))
    calc
      _ ≤ (h.val.selectedReserve α *
          (((k+1).factorial : ℝ)⁻¹ *
            ‖contractionCovarianceProduct (C.submatrix bs ws) hist‖ *
              ((4*Real.exp 4)^(k+2) *
                ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i)))) *
            ((k+1).factorial : ℝ) := by nlinarith only [h₂]
      _ = _ := by field_simp
  have hconvert := ENNReal.ofReal_le_ofReal hreal
  have hmult :
      (ENNReal.ofReal (h.val.selectedReserve α) *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
            (Fin.elim0 : Fin 0 → E) H Fin.elim0‖ₑ) *
        ((k+1).factorial : ℝ≥0∞) ≤
        h.val.selectedMass α C *
          (ENNReal.ofReal ((4*Real.exp 4)^(k+2)) *
            ∏ i, ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i))) := by
    calc
      _ = ENNReal.ofReal
          (h.val.selectedReserve α *
            ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
              (Fin.elim0 : Fin 0 → E) H Fin.elim0‖ * ((k+1).factorial : ℝ)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hreserve (norm_nonneg _)),
          ENNReal.ofReal_mul hreserve, ← ofReal_norm, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal
          (h.val.selectedReserve α *
            ‖contractionCovarianceProduct (C.submatrix bs ws) hist‖ *
              ((4*Real.exp 4)^(k+2) *
                ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (p i))) := hconvert
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hreserve (norm_nonneg _)),
          ENNReal.ofReal_mul hreserve, hselected,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (4*Real.exp 4)^(k+2)),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => hactivity i)]
        rw [ENNReal.ofReal_mul hreserve]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity :
      ((k+1).factorial : ℝ≥0∞) ≠ 0)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact hmult

/-- Feed each kept quartet's own principal residual and patch price into
the rooted profile. The `keep` predicate can be the PRINCIPAL-LONG
cut on the original native history; no determinant or patch is shared
between different histories. -/
theorem uvPrincipalTuple_quarticRootProfile_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {E : Finset CoefficientRgEdge}
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0)
    {s sMax a v : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a)
    (hv : 0 < v)
    (g : Pt → ℝ) (hg : ∀ z, 0 ≤ g z) (hgs : Summable g)
    (root : Q[T]) (activity : TorusFirstTreesInput T J[T,E] → ℝ≥0∞)
    (δ L : ℝ≥0∞)
    (keep : ∀ (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]),
      UVNativeTupleHistory P → Prop)
    (hline : ∀ x, (∑' y, ENNReal.ofReal (4*Real.exp 4) *
      (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)) ≤ L)
    (hactivity : ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((s*(4*Real.exp 4)) *
        (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (ENNReal.ofReal (Real.exp (a^2*sMax/(2*η)) *
          Real.exp (η * vacuumTorusInputSize p)) * activity p)) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (torusFirstTreesInputSupport p) else 0) ≤ δ)
    (hactivity_eq : ∀ p, activity p =
      ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))
    (hpatch : ∀ k P (h : {h : UVNativeTupleHistory P // h.degree = 4}),
      keep k P h.val →
      uvPrincipalAllocatedPatchPrice C chart w G.twist η M
        (h.val.assign (n := 1) (fun _ => 0))) :
    let input (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
      Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) :=
      {h : UVNativeTupleHistory P // h.degree = 4}
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (input k q) // h.degree = 4}
    let full k P (h : UVNativeTupleHistory (k := k) P) :=
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
        (h.assign (n := 1) (fun _ => 0)) Fin.elim0
    let bb k P h := if keep k P h then full k P h else 0
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (s^4) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * j.2.2.val.regularLength D hT j.2.1)))) *
        ‖bb j.1 (input j.1 j.2.1) j.2.2.val‖ₑ) *
        ENNReal.ofReal (vacuumShortQuotientLine T g
          (j.2.2.val.emitter (slot j)).2.1 root)) ≤
        (δ / (1-4*(L*δ/ENNReal.ofReal v))) * ENNReal.ofReal (4 * ∑' z, g z) := by
  classical
  intro input H A full bb
  have hprice (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E])
      (h : H k P) (hk : keep k P h.val) :
      ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s)) *
          ‖full k P h.val‖ₑ ≤
        (h.val.selectedMass (a * Real.sqrt s) C *
          (ENNReal.ofReal ((4*Real.exp 4)^(k+2)) * ∏ i, activity (P i))) /
          ((k+1).factorial : ℝ≥0∞) := by
    simpa only [full, hactivity_eq] using
      (uvPrincipalTuple_quartet_historyPrice_le_of_patchPrice
        (α := a * Real.sqrt s) D Q hT cut w d hd hangle hcut G C chart hη hM P h hdet
        (hpatch k P h hk))
  exact PhysicalT3Successor.uvPrincipalTuple_quarticRootProfile_le_of_historyPrices
    (K := 4*Real.exp 4) D β ξ hT cut G.twist C E hs hMax ha hη
    (by
      have he : 1 ≤ Real.exp 4 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by norm_num)
      nlinarith [he]) hv g hg hgs
    root activity δ L keep hline
    hactivity hprice

end TiltedIsing.Impl.RG.Packet3
