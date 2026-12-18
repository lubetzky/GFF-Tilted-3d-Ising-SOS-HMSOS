-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTailReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVHistorySplit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # The ordinary endpoint carrier of the zero-source planar UV series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- A free-source endpoint makes every unmarked planar row vanish.
The factor is zero before attaching the planar root divisor. -/
theorem physicalT3_nativeUVPlanarRow_eq_zero_of_freeSource
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory P)
    (v : Fin (k+1)) (hv : (P v).isRight) :
    physicalT3NativeUVPlanarRow D β ξ w f P h = 0 := by
  have hAmp : vacuumPlanarAllocatedAmplitude D β ξ w (P v) [] = 0 := by
    rw [vacuumPlanarAllocatedAmplitude, ite_eq_left ⟨hv, rfl⟩]
  have hProd : (∏ u, vacuumPlanarAllocatedAmplitude D β ξ w (P u) []) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ v) hAmp
  simp only [physicalT3NativeUVPlanarRow, hProd, mul_zero, zero_mul]

/-- Every nonzero planar UV term is indexed by an ordinary tuple, with
its original ordered history and its own planar root divisor. -/
theorem physicalT3_nativeUVPlanarOrder_eq_ordinary
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) (k : ℕ) :
    let ordinary (p : Fin (k+1) → RGPlanarPattern) :
        Fin (k+1) → TorusFirstTreesPlanarInput := fun v => .inl (p v)
    physicalT3NativeUVPlanarOrder D β ξ w f (k+1) =
      ∑' a : Σ p, VacuumBarePlanarHistory (ordinary p),
        physicalT3NativeUVPlanarRootedRow D β ξ w f (ordinary a.1) a.2 := by
  intro ordinary
  let I := Σ p, VacuumBarePlanarHistory (ordinary p)
  let A := Σ P : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory P
  let row (a : A) := physicalT3NativeUVPlanarRootedRow D β ξ w f a.1 a.2
  let e (a : I) : A := ⟨ordinary a.1, a.2⟩
  change (∑' a : A, row a) = ∑' a : I, row (e a)
  apply tsum_eq_tsum_of_ne_zero_bij (fun a : Function.support (row ∘ e) => e a.val)
  · intro a b hab
    apply Subtype.ext
    rcases a with ⟨⟨p, h⟩, hp⟩
    rcases b with ⟨⟨p', h'⟩, hp'⟩
    have heq : p = p' := by
      funext v
      exact Sum.inl.inj (congrFun (congrArg Sigma.fst hab) v)
    subst p'
    exact congrArg (Sigma.mk p) (eq_of_heq (Sigma.mk.inj_iff.mp hab).2)
  · rintro ⟨P, h⟩ ha
    have hOrd (v : Fin (k+1)) : ∃ p : RGPlanarPattern, P v = .inl p := by
      cases hv : P v with
      | inl p => exact ⟨p, rfl⟩
      | inr a =>
        have hZero := physicalT3_nativeUVPlanarRow_eq_zero_of_freeSource D β ξ w f P h v
          (by simp [hv])
        exact (ha (by simp [row, physicalT3NativeUVPlanarRootedRow, hZero])).elim
    choose p hp using hOrd
    have hP : P = ordinary p := funext hp
    subst P
    exact ⟨⟨⟨p,h⟩, ha⟩, rfl⟩
  · intro a
    rfl

/-- The displacement of each selected line in the independent planar
history's own ordering and in the native covariance coordinates. -/
@[expose] noncomputable def physicalT3NativeUVPlanarDisplacement {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (i : VacuumBarePlanarHistory P)
    (l : Fin i.2.1.val.toList.length) : HexCoord :=
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun j => !(label j).2) i.1.val
  let h := i.2.2.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  let a := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l)
  let d := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l)
  torusFirstStepModeCoordinates (label (b a)).1 - torusFirstStepModeCoordinates (label (w d)).1

/-- The planar tail pays the internal length of a size-matched reference
tuple. This permits using the transported internal tree on a projection
fibre. The line lengths, signed row and root divisor are those of the
original planar history. -/
theorem physicalT3_nativeUVPlanarTailMass_of_reference_and_weightedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ)
    (σ μ c cutoff : ℝ) (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hcμ : c ≤ μ)
    (B : ℝ≥0∞) :
    let I := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory P
    ∀ ref : (a : I) → Fin (a.1+1) → TorusFirstTreesPlanarInput,
    (∀ a v, (ref a v).edges.card = (a.2.1 v).edges.card) →
    let row (a : I) := physicalT3NativeUVPlanarRow D β ξ w f a.2.1 a.2.2
    let root (a : I) := 0 ∈ physicalT3NativeUVPlanarCells a.2.1
    let weighted (a : I) := ENNReal.ofReal
      (((∏ v, Real.exp (σ * (a.2.1 v).edges.card)) *
        vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μ) a.2.2) * ‖row a‖)
    let long (a : I) := cutoff ≤ (∑ v, vacuumInputConnectingLength (ref a v)) +
      ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2 l))
    (∑' a : I, if root a then weighted a else 0) ≤ B →
    (∑' a : I, if long a then ENNReal.ofReal
      ‖physicalT3NativeUVPlanarRootedRow D β ξ w f a.2.1 a.2.2‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt cutoff)) * B := by
  intro I ref hSizeEq row root weighted long hMass
  let rate := Real.exp (-c * Real.sqrt cutoff)
  refine (show _ ≤ ∑' a : I, if root a ∧ long a then ENNReal.ofReal
      ‖row a‖ else 0 from ENNReal.tsum_le_tsum fun a => ?_).trans ?_
  · by_cases hl : long a
    · by_cases hr : root a
      · have hd : 1 ≤ ((physicalT3NativeUVPlanarCells a.2.1).card : ℝ) :=
          by exact_mod_cast Finset.card_pos.mpr ⟨0, hr⟩
        rw [ite_eq_left hl, ite_eq_left ⟨hr, hl⟩, physicalT3NativeUVPlanarRootedRow,
          ite_eq_left hr, norm_div, Complex.norm_natCast]
        exact ENNReal.ofReal_le_ofReal (div_le_self (norm_nonneg _) hd)
      · have hr' : 0 ∉ physicalT3NativeUVPlanarCells a.2.1 := hr
        simp only [physicalT3NativeUVPlanarRootedRow, ite_eq_left hl, ite_eq_right hr',
          ite_eq_right (not_and_of_not_left _ hr), norm_zero, ENNReal.ofReal_zero, le_refl]
    · simp only [ite_eq_right hl, ite_eq_right (not_and_of_not_right _ hl), le_refl]
  apply vacuumRooted_tail_mass_le_of_reserve row weighted root long rate hMass
  intro a _ ha
  have hPay := physicalT3_nativeUVLongRow_le_of_sizeAndLineReserves (ref a)
    (physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2) σ μ c cutoff hc hcσ hcμ (row a) ha
  simp_rw [hSizeEq a] at hPay
  have hSize : 0 ≤ ∏ v, Real.exp (σ * ((a.2.1 v).edges.card : ℝ)) :=
    Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hLine : 0 ≤ ∏ l, firstIntegrationSpatialWeight μ (physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2 l) :=
    Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hSize hLine)] at hPay
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hPay

/-- The unwrapped heavy tails are estimated on the same original planar
carrier as the bulk coefficient. Root divisors are formed on the plane,
also for rows whose footprints do not embed into the torus. -/
theorem physicalT3_nativeUVPlanarTailMass_of_weightedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ)
    (σ μ c cutoff : ℝ) (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hcμ : c ≤ μ)
    (B : ℝ≥0∞) :
    let I := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory P
    let row (a : I) := physicalT3NativeUVPlanarRow D β ξ w f a.2.1 a.2.2
    let root (a : I) := 0 ∈ physicalT3NativeUVPlanarCells a.2.1
    let weighted (a : I) := ENNReal.ofReal
      (((∏ v, Real.exp (σ * (a.2.1 v).edges.card)) *
        vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μ) a.2.2) * ‖row a‖)
    let long (a : I) := cutoff ≤ (∑ v, vacuumInputConnectingLength (a.2.1 v)) +
      ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2 l))
    (∑' a : I, if root a then weighted a else 0) ≤ B →
    (∑' a : I, if long a then ENNReal.ofReal
      ‖physicalT3NativeUVPlanarRootedRow D β ξ w f a.2.1 a.2.2‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt cutoff)) * B :=
  physicalT3_nativeUVPlanarTailMass_of_reference_and_weightedMass D β ξ w f σ μ c cutoff
    hc hcσ hcμ B (fun a => a.2.1) (fun _ _ => rfl)

/-- Shortness of an ordinary planar history guarantees that the whole
footprint embeds in the site quotient. In particular every ordinary
nonembedded row satisfies the length test of the planar tail bound. -/
theorem physicalT3_nativeUVPlanarFootprint_injOn_of_short
    {k : ℕ} (T : RGTorusShape) (p : Fin (k+1) → RGPlanarPattern) :
    let P (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (p v)
    ∀ i : VacuumBarePlanarHistory P,
    (∑ v, vacuumInputConnectingLength (P v)) +
      (∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement P i l))) <
        vacuumTreeSystole T / 4 →
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (physicalT3NativeUVPlanarCells P : Set HexCoord) := by
  intro P i hShort
  let words := vacuumBarePlanarWords P
  let a := firstTreeInputWordFamily words
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun j => !(label j).2) i.1.val
  let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i.1.property)
  let bs := firstTreeRoleBlackSlot role i.1.property
  let ws := firstTreeRoleWhiteSlot role i.1.property
  let x j := label (bs j)
  let y j := label (ws j)
  let S := i.2.1.val
  let h := i.2.2.1.val
  have hPos (j : Fin (Fintype.card (FirstTreeInputSlot words))) :
      label j ∈ (P (a.owner j)).support :=
    (vacuumPlanar_bareWords_mem_iff_support P _ _).mp (List.get_mem _ _)
  have hx j : x j ∈ rgPlanarPatternSupportFinset (p (g.blackVertex j)) := hPos (bs j)
  have hy j : y j ∈ rgPlanarPatternSupportFinset (p (g.whiteVertex j)) := hPos (ws j)
  have hh : ContractionHistoryCompatible S.toList g.blackVertex g.whiteVertex h :=
    (Finset.mem_filter.mp i.2.2.1.property).2
  let pair (v : Fin (k+1)) : FirstTreeCanonicalInput := (p v, false)
  have hShift (v : Fin (k+1)) : (firstBulkInputTranslation 0 (pair v)).1 = p v := by
    change firstBulkTranslatePattern 0 (p v) = p v
    apply hmsosRgPlanarEdges_injective
    rw [firstBulkTranslatePattern_edges, show rgTranslatePlanarEdge 0 = id by
      funext e
      simp [rgTranslatePlanarEdge, translateHex], Finset.image_id]
  have hCells :
      witnessFirstStepPlanarVacuumCells ⟨k, fun v => firstBulkInputTranslation 0 (pair v)⟩ =
        physicalT3NativeUVPlanarCells P := by
    rw [physicalT3_nativeUVPlanarCells_ordinary p (fun _ => false)]
    unfold witnessFirstStepPlanarVacuumCells
    simp only [hShift]
  have hLength (l : Fin S.toList.length) :
      momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement P i l)) =
        momentumNorm (rgIntegerDisplacement
          ((x (jetKernelOneStepHistoryBlackEmbedding h l)).1 -
            (y (jetKernelOneStepHistoryWhiteEmbedding h l)).1)) := by
    unfold physicalT3NativeUVPlanarDisplacement
    change momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates ((x (jetKernelOneStepHistoryBlackEmbedding h l)).1) -
          torusFirstStepModeCoordinates ((y (jetKernelOneStepHistoryWhiteEmbedding h l)).1))) = _
    unfold momentumNorm
    congr 1
    simp only [torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
    ring
  have hFootprint := physicalT3_nativeUV_shortFootprint T pair (fun _ => 0) S i.2.1.property
    g.blackVertex g.whiteVertex h hh 0 x y hx hy
  simp only [add_zero] at hFootprint
  rw [← hCells]
  exact (hFootprint (by simpa only [hLength] using hShort)).1

/-- The nonembedded part of the independent planar density pays the
systole cutoff in its own weighted sum. The omitted terms keep their
planar covariances, cofactor and footprint divisor. -/
theorem physicalT3_nativeUVPlanarNonembeddedMass_of_weightedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) (T : RGTorusShape)
    (σ μ c : ℝ) (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hcμ : c ≤ μ) (B : ℝ≥0∞) :
    let I := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory P
    let cells (a : I) := physicalT3NativeUVPlanarCells a.2.1
    let weighted (a : I) := ENNReal.ofReal
      (((∏ v, Real.exp (σ * (a.2.1 v).edges.card)) *
        vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μ) a.2.2) *
        ‖physicalT3NativeUVPlanarRow D β ξ w f a.2.1 a.2.2‖)
    (∑' a : I, if 0 ∈ cells a then weighted a else 0) ≤ B →
    (∑' a : I, if ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (cells a : Set HexCoord) then
      ENNReal.ofReal ‖physicalT3NativeUVPlanarRootedRow D β ξ w f a.2.1 a.2.2‖ else 0) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (vacuumTreeSystole T / 4))) * B := by
  intro I cells weighted hMass
  have hTail := physicalT3_nativeUVPlanarTailMass_of_weightedMass D β ξ w f σ μ c
    (vacuumTreeSystole T / 4) hc hcσ hcμ B hMass
  let row (a : I) := ENNReal.ofReal ‖physicalT3NativeUVPlanarRootedRow D β ξ w f a.2.1 a.2.2‖
  let bad (a : I) := ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
    (cells a : Set HexCoord)
  let long (a : I) := vacuumTreeSystole T / 4 ≤ (∑ v, vacuumInputConnectingLength (a.2.1 v)) +
    ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement a.2.1 a.2.2 l))
  have hPointwise (a : I) : (if bad a then row a else 0) ≤ (if long a then row a else 0) := by
    by_cases hEmbed : bad a
    · rw [ite_eq_left hEmbed]
      by_cases hOrd : ∀ v, ∃ p : RGPlanarPattern, a.2.1 v = .inl p
      · rcases a with ⟨k,P,i⟩
        change ∀ v : Fin (k+1), ∃ p : RGPlanarPattern, P v = .inl p at hOrd
        choose p hp using hOrd
        have hP : P = fun v => Sum.inl (p v) := funext hp
        subst P
        have hl : long ⟨k, _, i⟩ := not_lt.mp
          (mt (physicalT3_nativeUVPlanarFootprint_injOn_of_short T p i) hEmbed)
        rw [ite_eq_left hl]
      · obtain ⟨v,hv⟩ := not_forall.mp hOrd
        have hRight : (a.2.1 v).isRight := by
          cases hV : a.2.1 v with
          | inl p => exact (hv ⟨p,hV⟩).elim
          | inr r => simp
        have hRow := physicalT3_nativeUVPlanarRow_eq_zero_of_freeSource D β ξ w f a.2.1 a.2.2 v hRight
        have hZero : row a = 0 := by
          simp [row, physicalT3NativeUVPlanarRootedRow, hRow]
        rw [hZero]
        exact bot_le
    · rw [ite_eq_right hEmbed]
      exact bot_le
  exact (ENNReal.tsum_le_tsum hPointwise).trans hTail

end TiltedIsing.Impl.RG.Packet3
