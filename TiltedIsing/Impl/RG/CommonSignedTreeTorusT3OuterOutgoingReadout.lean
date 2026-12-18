-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
import Mathlib.Tactic

/-! # Physical UV outgoing sites in the native shell field convention -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]

/-- The signed factor taking a spatial UV output basis vector to the
native shell site-field convention after the physical dual. The two
colours carry reciprocal powers of the quotient-volume normalization. -/
@[expose] noncomputable def physicalT3OuterOutgoingSiteUnit
    (T : RGTorusShape) (y : Fin 3 → ℂ) (rB rW : ℝ) (b : Bool) : ℂ :=
  let V : ℂ := Fintype.card Q[T]
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  if b then f * (N⁻¹ * (rB : ℂ)⁻¹)
  else -(V * (f⁻¹ * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))

/-- The outgoing Fourier transform and physical signed dual evaluate
an original UV output basis vector at its own quotient site, with the
two flavour labels and the exact shell units. In particular, summing
over lifted outgoing lines can keep these original sites and apply the
physical projection after forming their site vectors. -/
theorem physicalT3_outerOutgoing_basis_eq_siteGenerator
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (rB rW : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin (2*d)) :
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let b := (out j).2
    firstBulkDualGeneratorMap G.modes
        (lastModeSpatialGridMap G.twist rB rW out G.grid A.shell.p (Pi.single j 1)) =
      physicalT3OuterOutgoingSiteUnit T G.twist rB rW b •
        ∑ w : Fin 2, physicalT3SiteGenerator G A
          ((if b then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x) := by
  intro x b
  let τ := G.flavorTwist (physicalNativeShellChart A)
  let F := finiteVolumeBBFSiteField Γ[T] τ (finiteVolumeBBFGridField Γ[T] G.grid)
  let V : ℂ := Fintype.card Q[T]
  let D := firstBulkDualGeneratorMap G.modes
  have hV : V ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hblack (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hwhite (w : Fin 2) : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hbfl (w : Fin 2) : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have hwfl (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have hBW (w : Fin 2) :
      D (F (jetBlackLabel w) JetMultiIndex.zero (-x)) =
        V⁻¹ • F (jetWhiteLabel w) JetMultiIndex.zero x := by
    simp only [D, F, finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul,
      finiteVolumeBBFGridField, finiteVolumeBBFCharge, hblack, hwhite, hbfl, hwfl,
      ite_true, ite_false, map_sum, map_smul, firstBulkDualGeneratorMap_black,
      Finset.smul_sum, smul_smul, AddChar.inv_apply', AddChar.map_neg_eq_inv]
    apply Finset.sum_congr rfl
    intro χ _
    exact congrArg (fun z : ℂ => z • whiteVector (G.grid.symm (w, χ))) (mul_comm _ _)
  have hWB (w : Fin 2) :
      D (F (jetWhiteLabel w) JetMultiIndex.zero (-x)) =
        (-V) • F (jetBlackLabel w) JetMultiIndex.zero x := by
    simp only [D, F, finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul,
      finiteVolumeBBFGridField, finiteVolumeBBFCharge, hblack, hwhite, hbfl, hwfl,
      ite_true, ite_false, map_sum, map_smul, firstBulkDualGeneratorMap_white,
      Finset.smul_sum, smul_smul, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv,
      smul_neg, neg_mul]
    apply Finset.sum_congr rfl
    intro χ _
    change -(χ x • blackVector (G.grid.symm (w, χ))) =
      (-(V * (χ x * V⁻¹))) • blackVector (G.grid.symm (w, χ))
    have he : V * (χ x * V⁻¹) = χ x := by
      rw [mul_left_comm V, mul_inv_cancel₀ hV, mul_one]
    rw [he, neg_smul]
  let f := lastModeFourierNormalization T
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let c₁ := f * (N⁻¹ * (rB : ℂ)⁻¹)
  let c₂ := f⁻¹ * (V * (torusFirstStepModeGauge G.twist * (rW : ℂ)⁻¹))
  have hread := lastModeSpatialGridMap_single G.twist rB rW out G.grid A.shell.p j
  change _ = (if b then V * c₁ else V⁻¹ * c₂) •
    ∑ w : Fin 2, F (if b then jetBlackLabel w else jetWhiteLabel w) JetMultiIndex.zero (-x) at hread
  change D _ = physicalT3OuterOutgoingSiteUnit T G.twist rB rW b •
    ∑ w : Fin 2, F (if b then jetWhiteLabel w else jetBlackLabel w) JetMultiIndex.zero x
  rw [hread, map_smul, map_sum]
  cases b
  · simp only [Bool.false_eq_true, ite_false, hWB, physicalT3OuterOutgoingSiteUnit,
      ← Finset.smul_sum, smul_smul]
    congr 1
    change (V⁻¹ * c₂) * -V = _
    have hc₂ : c₂ = V * (f⁻¹ * (torusFirstStepModeGauge G.twist * (rW : ℂ)⁻¹)) := by
      unfold c₂
      ring
    rw [hc₂, ← mul_assoc V⁻¹, inv_mul_cancel₀ hV, one_mul]
    ring
  · simp only [ite_true, hBW, physicalT3OuterOutgoingSiteUnit, ← Finset.smul_sum, smul_smul]
    congr 1
    change (V * c₁) * V⁻¹ = c₁
    rw [mul_comm V, mul_assoc, mul_inv_cancel₀ hV, mul_one]

/-- The signed sum of outgoing images reads the actual UV generator
coordinate. Each summand carries its own output site and image up to the
physical projection. The lifted representatives may be chosen separately
at each output index. -/
theorem physicalT3_outerOutgoing_siteCoord_hasSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2)
    (j : Fin (2*G.modes)) (x : HexCoord) (o : Fin (2*d) → HexVertex)
    (hx : (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T p.1)
    (ho : ∀ l, quotientHex (rgPeriodLattice T.basis) (o l) = out l) :
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    let row (a : Fin (2*d) × Γ[T]) :=
      physicalTorusOuterOutgoingImage cut G.twist r p.2 x (o a.1) a.2 *
        G.projection O 0 (physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out a.1).2 •
          ∑ w : Fin 2, physicalT3SiteGenerator G (movingNativeChart O)
            ((if (out a.1).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
              torusFirstStepModeQuotientEquiv T (out a.1).1)) j
    Summable (fun a => ‖row a‖) ∧ HasSum row
      (physicalTorusOuterSiteMap G O cut r out (physicalTorusOuterWordVector p) j) := by
  intro rB rW row
  have h := physicalTorusOuterSiteMap_coord_hasSum_outgoingImages G O cut r out p j x o hx ho
  dsimp only at h
  simpa only [LinearMap.comp_apply, physicalT3_outerOutgoing_basis_eq_siteGenerator] using h

end TiltedIsing.Impl.RG.Packet3
