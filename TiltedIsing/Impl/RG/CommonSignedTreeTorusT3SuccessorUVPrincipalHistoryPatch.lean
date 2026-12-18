-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPatchPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import Mathlib.Tactic

/-! # Patch pressure on the original principal quartet history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped Classical InnerProductSpace

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Bind a principal pressure budget to the original native slots.
The bare covariance and the section correction use the same lift. The
two embeddings restrict the full patch to the history's fast slots,
preserving repeated sites in distinct endpoint occurrences. The
chart hypotheses compare the chosen principal lift with the actual
cut-open black and white endpoint patches. -/
theorem physicalT3_uvPrincipalTreeResidual_mul_patch_le_of_liftedGram
    {T : RGTorusShape} (y : Fin 3 → ℂ) (weight : LiquidHoneycombWeights)
    (hy : ∀ d, ‖y d‖ = 1)
    {E : Finset (RGTorusEdgeOrbit T)} {k n m : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T E)
    (chart : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (i : TorusFirstStepBBFCoordinateIndex (d := n)
      (firstTreeInputWordFamily (physicalTorusOuterWords p))
      (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p) l).2 != 0))
    (o : X[T] → HexCoord)
    (hB : ∀ v l, o ((chart v).selected.black l : X[T]) = (chart v).selected.black l)
    (hW : ∀ v l, o ((chart v).selected.white l : X[T]) = (chart v).selected.white l)
    (loc : HexVertex → Fin m) (bare : HexCoord → HexCoord → ℂ)
    (J : Matrix (Fin m) (Fin m) ℂ)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (U₀ W₀ : HexCoord → H₀)
    {η a₀ a₁ c₀ c₁ M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hUL : a₀ + a₁ ≤ η/2) (hWR : c₀ + c₁ ≤ η/4)
    (hU₀ : ∀ i, ‖U₀ i‖ ≤ a₀) (hW₀ : ∀ i, ‖W₀ i‖ ≤ c₀)
    (hbase : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * y d *
      bare (x + honeycombOffset d) z) = (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ) :
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords p)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords p))
      (firstTreeBalancedRoleEnum role i.1.property)
    let bs := firstTreeRoleBlackSlot role i.1.property
    let ws := firstTreeRoleWhiteSlot role i.1.property
    let tree := i.2.1.val
    let hist := i.2.2.1.val
    let patch v := (chart v).selected
    let patchT v := torusEntropyPatches_quotientPatchSupport T (chart v).a (chart v).b
      (torusFirstTreesInputPattern (p v)) (patch v) (chart v).black_range (chart v).white_range
    let Z := Σ v, Fin (chart v).n
    let pairs := Fintype.card Z
    let e : Fin pairs ≃ Z := (Fintype.equivFin Z).symm
    let x (a : Fin pairs) := (patch (e a).1).white (e a).2
    let z (a : Fin pairs) := (patch (e a).1).black (e a).2
    let B := vacuumFirstChangeLeftPatch patchT e weight y
    let J' : Matrix (Fin pairs) (Fin pairs) ℂ :=
      (physicalT3MatchedSiteCovariance y o loc J).submatrix
        (fun a => (rgBerezinCoordinateIndex T).symm (x a : X[T]))
        (fun a => (rgBerezinCoordinateIndex T).symm (z a : X[T]))
    let P' : Matrix (Fin pairs) (Fin pairs) ℂ := Matrix.of (fun a b => bare (x a) (z b)) + J'
    let baseSite : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ := fun a b =>
      bare (o (rgBerezinCoordinateIndex T a)) (o (rgBerezinCoordinateIndex T b))
    let C := (baseSite + physicalT3MatchedSiteCovariance y o loc J).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let Kdet := ∏ v, ‖((chart v).patchMatrix weight y).det‖
    let missing := ∑ v, Fintype.card (patch v).Residual
    let deleted := pairs - firstTreeRoleCount role .fastBlack + tree.toList.length
    ∀ {H₁ H : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (U₁ W₁ : Fin pairs → H₁) (F G : Fin pairs → H),
    (∀ a b, (B * J') a b = ⟪U₁ a,W₁ b⟫_ℂ) →
    (∀ a b, P' a b = ⟪F a,G b⟫_ℂ) →
    (∀ a, ‖U₁ a‖ ≤ a₁) → (∀ a, ‖W₁ a‖ ≤ c₁) →
    (∀ a, ‖F a‖ ≤ M) → (∀ a, ‖G a‖ ≤ M) →
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * Kdet ≤
      (Real.exp (η*pairs) * (1+(4*(1+M)/η)*(3*M))^missing) * (4*Real.exp 4)^deleted ∧
      2 * (pairs - firstTreeRoleCount role .fastBlack) = firstTreeRoleCount role .external := by
  classical
  intro slots role f bs ws tree hist patch patchT Z pairs e x z B J' P' baseSite C Kdet missing
    deleted H₁ H _ _ _ _ U₁ W₁ F G hJ hP hU₁ hW₁ hF hG
  let Γ := rgPeriodLattice T.basis
  let q := firstTreeRoleCount role .fastBlack
  obtain ⟨white,black,hwhite,hblack,hcount⟩ := physicalField_nativeBBFSlots_embed_in_patch p chart i.1
  let slotsB : Fin q ↪ Fin pairs := white.trans e.symm.toEmbedding
  let slotsW : Fin q ↪ Fin pairs := black.trans e.symm.toEmbedding
  let b (a : Fin pairs) := (e a).1
  let siteB (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (x a : HexCoord ⧸ Γ)
  let siteW (a : Fin pairs) := (rgBerezinCoordinateIndex T).symm (z a : HexCoord ⧸ Γ)
  have hsiteB (a : Fin pairs) : rgBerezinCoordinateIndex T (siteB a) = (x a : HexCoord ⧸ Γ) :=
    (rgBerezinCoordinateIndex T).apply_symm_apply _
  have hsiteW (a : Fin pairs) : rgBerezinCoordinateIndex T (siteW a) = (z a : HexCoord ⧸ Γ) :=
    (rgBerezinCoordinateIndex T).apply_symm_apply _
  have hCb : (fun a => siteB (slotsB a)) = Prod.fst ∘ slots ∘ bs := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    rw [hsiteB]
    change ((patch (e (e.symm (white a))).1).white (e (e.symm (white a))).2 : HexCoord ⧸ Γ) = _
    rw [e.apply_symm_apply]
    exact (hwhite a).2
  have hCw : (fun a => siteW (slotsW a)) = Prod.fst ∘ slots ∘ ws := by
    funext a
    apply (rgBerezinCoordinateIndex T).injective
    rw [hsiteW]
    change ((patch (e (e.symm (black a))).1).black (e (e.symm (black a))).2 : HexCoord ⧸ Γ) = _
    rw [e.apply_symm_apply]
    exact (hblack a).2
  have hb : b ∘ slotsB = f.blackVertex := by
    funext a
    change (e (e.symm (white a))).1 = _
    rw [e.apply_symm_apply]
    exact (hwhite a).1
  have hw : b ∘ slotsW = f.whiteVertex := by
    funext a
    change (e (e.symm (black a))).1 = _
    rw [e.apply_symm_apply]
    exact (hblack a).1
  have hread : P' = (baseSite + physicalT3MatchedSiteCovariance y o loc J).submatrix siteB siteW := by
    ext a l
    change bare (x a) (z l) + (physicalT3MatchedSiteCovariance y o loc J) (siteB a) (siteW l) =
      bare (o (rgBerezinCoordinateIndex T (siteB a))) (o (rgBerezinCoordinateIndex T (siteW l))) +
        (physicalT3MatchedSiteCovariance y o loc J) (siteB a) (siteW l)
    rw [hsiteB,hsiteW]
    rw [show o (x a : X[T]) = x a from hW _ _, show o (z l : X[T]) = z l from hB _ _]
  have hC : P'.submatrix slotsB slotsW = C := by
    rw [hread]
    change (baseSite + physicalT3MatchedSiteCovariance y o loc J).submatrix
      (fun a => siteB (slotsB a)) (fun a => siteW (slotsW a)) = _
    rw [hCb,hCw]
  let bad := Finset.univ.filter (fun a : Fin pairs => ¬(patch (e a).1).IsInterior (e a).2)
  have hbad : bad.card = missing := vacuumFirstChange_patchResidual_card patch e
  have hcomplete (a : Fin pairs) (ha : a ∉ bad) :
      (patchT (e a).1).patch (e a).2 ≠ none ∧
        ∀ d, ∃ l', (patchT (e a).1).patch l' = (patchT (e a).1).patch (e a).2 ∧
          (patch (e a).1).white l' = (patch (e a).1).black (e a).2 + honeycombOffset d := by
    have hi : (patch (e a).1).IsInterior (e a).2 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change (patch (e a).1).patch (e a).2 ≠ none ∧
        ∀ d, ∃ l', (patch (e a).1).patch l' = (patch (e a).1).patch (e a).2 ∧ _
    simpa only [add_zero] using vacuumFirstChange_patchInterior_translate (patch (e a).1) 0 (e a).2 hi
  have hbound := uvPrincipalResidual_mul_patch_le_of_sectionGram y weight hy patchT e
    tree b b (fun _ => rfl) slotsB slotsW hist (fun v => (patch v).black)
    (fun v => (patch v).white) z (fun _ _ => rfl) (fun _ _ => rfl) bad hcomplete bare J'
    U₀ W₀ U₁ W₁ F G hη hM hUL hWR hU₀ hW₀ hU₁ hW₁ hF hG hbase hJ hP
  change ‖outerResidualIntegral tree (b ∘ slotsB) (b ∘ slotsW) hist
    (P'.submatrix slotsB slotsW)‖ * Kdet ≤ _ at hbound
  rw [hb, hw, hC, hbad] at hbound
  exact ⟨hbound.trans_eq (vacuumFirstChange_borderCost _ deleted), hcount⟩

/-- The bare and section matrices in the principal parent evaluate
on the same local gauges. This identifies the covariance in the
history pressure estimate when using the parent's site-coordinate
hypothesis. -/
theorem uvPrincipalMatchedSiteCovariance_addFast_eq
    {T : RGTorusShape} {m : ℕ} (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (loc : HexVertex → Fin m) (x : Fin m → Pt) (f : Pt → ℂ)
    (hx : ∀ q : X[T], ∀ c : Bool, x (loc (o q, c)) = torusFirstStepModeCoordinates (o q))
    (J : Matrix (Fin m) (Fin m) ℂ) :
    let fast : Matrix (Fin m) (Fin m) ℂ := fun i j => f (x i - x j)
    let bare : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ := fun i j =>
      let a := o (rgBerezinCoordinateIndex T i)
      let b := o (rgBerezinCoordinateIndex T j)
      torusFirstTreesWhiteSiteGauge y a *
        f (torusFirstStepModeCoordinates a - torusFirstStepModeCoordinates b) *
        torusFirstTreesBlackSiteGauge y b
    physicalT3MatchedSiteCovariance y o loc (fast + J) =
      bare + physicalT3MatchedSiteCovariance y o loc J := by
  intro fast bare
  ext i j
  let a := o (rgBerezinCoordinateIndex T i)
  let b := o (rgBerezinCoordinateIndex T j)
  let l := loc (whiteVertex a)
  let r := loc (blackVertex b)
  let u := torusFirstTreesWhiteSiteGauge y a
  let v := torusFirstTreesBlackSiteGauge y b
  change u * (fast l r + J l r) * v = bare i j + u * J l r * v
  have hl : x l = torusFirstStepModeCoordinates a := hx _ false
  have hr : x r = torusFirstStepModeCoordinates b := hx _ true
  have hb : bare i j = u * f (torusFirstStepModeCoordinates a - torusFirstStepModeCoordinates b) * v := rfl
  simp only [fast, hl, hr, hb, mul_add, add_mul]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

