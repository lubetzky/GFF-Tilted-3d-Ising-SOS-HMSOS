-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedPairSection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterImageShift

/-! # Lifted positions of the two released UV patch images -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- At fixed original fast sites the two patch images become zero images
at two separately lifted patch positions. The ordered black and white
external displacements use opposite conventions. -/
theorem uvOuterSiteLine_releasedPair_eq_principal
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    (xb xw zb zw : HexCoord) (γb γw : Γ[T]) :
    let pb := (torusFirstStep_periodModeEquiv T).symm γb
    let pw := (torusFirstStep_periodModeEquiv T).symm γw
    physicalT3OuterSiteLine cut y r 1 xb zb γb =
      physicalT3OuterSiteLine cut y r 1 xb (zb - pb.val) (0 : Γ[T]) ∧
    physicalT3OuterSiteLine cut y r 0 xw zw γw =
      physicalT3OuterSiteLine cut y r 0 xw (zw + pw.val) (0 : Γ[T]) := by
  intro pb pw
  exact ⟨by
    simpa only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using
      physicalT3_outerSiteLine_eq_zeroImage_shift cut y r 1 xb zb γb,
    by simpa only [ite_true] using
      physicalT3_outerSiteLine_eq_zeroImage_shift cut y r 0 xw zw γw⟩

/-- The actual section positions for the independently released black
and white images, in the same mode coordinates as the lower covariance. -/
@[expose] noncomputable def UVTaggedReleasedPairAddress.liftedPositions
    {T : RGTorusShape} {d : ℕ}
    (p : UVTaggedReleasedPairAddress T d)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) : Pt × Pt :=
  (torusFirstStepModeCoordinates (o (out p.1.1).1) - p.1.2.val,
    torusFirstStepModeCoordinates (o (out p.2.1).1) + p.2.2.val)

/-- The two independent signed image lifts preserve their ordered
quotient positions, even for a repeated physical patch position. -/
theorem UVTaggedReleasedPairAddress.liftedPositions_project {T : RGTorusShape} {d : ℕ}
    (p : UVTaggedReleasedPairAddress T d)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x) :
    ((p.liftedPositions out o).1 : Q[T]) = torusFirstStepModeQuotientEquiv T (out p.1.1).1 ∧
    ((p.liftedPositions out o).2 : Q[T]) = torusFirstStepModeQuotientEquiv T (out p.2.1).1 := by
  have hzero (γ : Γ[T]) : (QuotientAddGroup.mk' Γ[T]) γ.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr γ.property
  have hpos (a : Fin (2 * d)) :
      (QuotientAddGroup.mk' Γ[T]) (torusFirstStepModeCoordinates (o (out a).1)) =
        torusFirstStepModeQuotientEquiv T (out a).1 :=
    (torusFirstStepModeQuotientEquiv_mk T _).symm.trans (congrArg _ (ho (out a).1))
  constructor
  · change (QuotientAddGroup.mk' Γ[T]) (_ - _) = _
    rw [map_sub, hzero, sub_zero, hpos]
  · change (QuotientAddGroup.mk' Γ[T]) (_ + _) = _
    rw [map_add, hzero, add_zero, hpos]

/-- Every compensator coefficient at the original release address
can be read at its two actual lifted plane positions. The patch factors
are the principal signed lines at precisely those positions. -/
theorem uvTaggedReleasedPairRow_eq_pairing_at_liftedPositions
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (i j : Fin (Fintype.card X[T])) (k : ℕ) (p : UVTaggedReleasedPairAddress T d)
    (hp : (out p.1.1).2 = false ∧ (out p.2.1).2 = true) :
    let x := p.liftedPositions out o
    let R := torusFirstStepModeCoordinates
    uvTaggedReleasedPairRow G S O cut r out o i j k p =
      physicalT3OuterSiteLine cut G.twist r 1 (o (rgBerezinCoordinateIndex T i)) (R.symm x.1) (0 : Γ[T]) *
        uvTaggedReleasedPairing G S O k (x.1 : Q[T]) (x.2 : Q[T]) *
        physicalT3OuterSiteLine cut G.twist r 0 (o (rgBerezinCoordinateIndex T j)) (R.symm x.2) (0 : Γ[T]) := by
  intro x R
  obtain ⟨hx, hy⟩ := p.liftedPositions_project out o ho
  obtain ⟨hb, hw⟩ := uvOuterSiteLine_releasedPair_eq_principal cut G.twist r
    (o (rgBerezinCoordinateIndex T i)) (o (rgBerezinCoordinateIndex T j))
    (o (out p.1.1).1) (o (out p.2.1).1) p.1.2 p.2.2
  have hmode (γ : Γ[T]) :
      R ((torusFirstStep_periodModeEquiv T).symm γ).val = γ.val :=
    congrArg Subtype.val ((torusFirstStep_periodModeEquiv T).apply_symm_apply γ)
  have hb' : R.symm x.1 = o (out p.1.1).1 - ((torusFirstStep_periodModeEquiv T).symm p.1.2).val := by
    apply R.injective
    rw [R.apply_symm_apply, map_sub, hmode]
    rfl
  have hw' : R.symm x.2 = o (out p.2.1).1 + ((torusFirstStep_periodModeEquiv T).symm p.2.2).val := by
    apply R.injective
    rw [R.apply_symm_apply, map_add, hmode]
    rfl
  rw [uvTaggedReleasedPairRow, ite_eq_left hp, hb, hw, ← hx, ← hy, hb', hw']

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
