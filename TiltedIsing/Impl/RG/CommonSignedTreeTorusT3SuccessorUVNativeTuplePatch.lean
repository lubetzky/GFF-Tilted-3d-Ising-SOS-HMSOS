-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitNativeResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
import Mathlib.Tactic

/-! # Joint native patch prices for the labelled lower UV tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem prod_mul_residual_le_of_patchPrices
    {ι : Type} [Fintype ι] (coeff det cost : ι → Bool → ℝ) {b K : ℝ}
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hc : ∀ i tag, 0 ≤ coeff i tag) (hd : ∀ i tag, 0 ≤ det i tag)
    (hcost : ∀ i tag, 0 ≤ cost i tag)
    (hne : ∀ i tag, coeff i tag ≠ 0 → det i tag ≠ 0)
    (hpatch : ∀ tag : ι → Bool, b * (∏ i, det i (tag i)) ≤ K * ∏ i, cost i (tag i)) :
    (∏ i, ∑ tag, coeff i tag) * b ≤ K * ∏ i, ∑ tag, coeff i tag / det i tag * cost i tag := by
  rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro tag _
  by_cases he : ∃ i, coeff i (tag i) = 0
  · obtain ⟨i,hi⟩ := he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    exact mul_nonneg hK (Finset.prod_nonneg fun v _ =>
      mul_nonneg (div_nonneg (hc v _) (hd v _)) (hcost v _))
  · have hp (i : ι) : det i (tag i) ≠ 0 := hne i _ (fun hz => he ⟨i,hz⟩)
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

/-- Every original unmarked native tuple pays the joint residual with
the thin and fat patch price of each labelled owner. The selected
covariance product and the arity factorial stay in the original row.
The bound allows repeated owners and any number of emitted slots. -/
theorem physicalT3_uvNativeTuple_BBF_norm_le_of_patchStencil
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) n)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol (torusFirstStepActualModeMomentum G.twist χ) - 1‖) ≤ A₀ →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let hist := h.2.2.2.1.val
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h Fin.elim0‖ ≤
      ((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (C.submatrix b v) hist‖ *
        ((4 * Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) *
          ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (h.1 i)) := by
  intro C symbol χs hSpec hStencil label role b v hist hdet
  let tree := h.2.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let A := C.submatrix b v
  let B := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist A‖
  let K := (4 * Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k)
  let det (i : Fin (k+1)) (tag : Bool) := ‖((chart (h.1 i) tag).patchMatrix w G.twist).det‖
  let coeff (i : Fin (k+1)) (tag : Bool) := vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 i)
  let cost (i : Fin (k+1)) (tag : Bool) :=
    Real.exp (η * (chart (h.1 i) tag).n) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart (h.1 i) tag).selected.Residual)
  let endpoint (i : Fin (k+1)) :=
    physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E 0) (h.1 i)
  have hw : cut.cutoff.weights = w := by rw [hcut]; rfl
  have ht : tree.toList.length = k := by
    rw [Finset.length_toList]
    apply Nat.add_right_cancel (m := 1)
    simpa only [tree, Fintype.card_fin] using wickSpanningTrees_card h.2.2.1.property
  have hpatch (tag : Fin (k+1) → Bool) : B * (∏ i, det i (tag i)) ≤ K * ∏ i, cost i (tag i) := by
    have H := physicalFieldNativeTorusTreeResidual_mul_patch_le_of_stencilMass
      G cut S O w d hd hangle hchart hscale hO hinside hcut hsep r hr h.1
      (fun i => chart (h.1 i) (tag i)) h.2 0 hy₀ hy₁ hy₂ hη hA₀ hA₀η hM hSpec hStencil
    let pairs := ∑ i, (chart (h.1 i) (tag i)).n
    let left := firstTreeRoleCount role .fastBlack
    have hcount : 2 * (pairs-left) = physicalT3OuterEmittedDegree h := H.2
    have hremoved : pairs-left = physicalT3OuterEmittedDegree h / 2 := by omega
    have hlocal : B * (∏ i, det i (tag i)) ≤
        (Real.exp (η * (pairs : ℝ)) *
          (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
            (∑ i, Fintype.card (chart (h.1 i) (tag i)).selected.Residual)) *
          (4 * Real.exp 4)^(pairs-left + tree.toList.length) := H.1
    have hprod : (∏ i, cost i (tag i)) =
        Real.exp (η * (pairs : ℝ)) *
          (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)) ^
            (∑ i, Fintype.card (chart (h.1 i) (tag i)).selected.Residual) := by
      simp only [cost, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
        pairs, Nat.cast_sum, Finset.mul_sum]
    rw [hremoved, ht, ← hprod] at hlocal
    exact hlocal.trans_eq (mul_comm _ _)
  have hcoeff (i : Fin (k+1)) (tag : Bool) : 0 ≤ coeff i tag := by
    unfold coeff
    cases h.1 i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hcost (i : Fin (k+1)) (tag : Bool) : 0 ≤ cost i tag := by
    dsimp only [cost]
    positivity
  have hAmp (i : Fin (k+1)) : ‖endpoint i‖ ≤ ∑ tag, coeff i tag := by
    simpa only [endpoint, coeff, hw] using physicalT3_uvAmplitude_zero_norm_le_split Q hT cut G.twist (h.1 i)
  have hmass : (∏ i, ‖endpoint i‖) * B ≤ K * ∏ i, uvUnaryTorusPatchActivity Q hT w G.twist η M chart (h.1 i) :=
    (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hAmp i))
      (norm_nonneg _)).trans (prod_mul_residual_le_of_patchPrices coeff det cost
        (norm_nonneg _) (by dsimp only [K]; positivity) hcoeff (fun _ _ => norm_nonneg _)
        hcost (fun i => hdet (h.1 i)) hpatch)
  have hf : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε,hε⟩ := f.wickSign_is_unit_sign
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
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, hf, hsign, mul_one, endpoint, B]
    ac_rfl
  rw [hrow]
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

end TiltedIsing.Impl.RG.Packet3
