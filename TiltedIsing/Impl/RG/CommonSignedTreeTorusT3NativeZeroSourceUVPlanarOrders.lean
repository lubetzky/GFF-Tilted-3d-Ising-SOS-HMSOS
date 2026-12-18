-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarSeries
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumProjection
import Mathlib.Tactic

/-! # Bulk ultraviolet vacuum orders on their own planar footprint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped Classical ENNReal

noncomputable section

/-- The distinct cells of the complete planar input tuple. An ordinary
tuple uses the same cells for either choice of patch flag. -/
@[expose] def physicalT3NativeUVPlanarCells {k : ℕ}
    (U : Fin (k+1) → TorusFirstTreesPlanarInput) : Finset HexCoord :=
  (Finset.univ.biUnion fun v => (U v).support).image Prod.fst

theorem physicalT3_nativeUVPlanarCells_mem_iff {k : ℕ}
    (U : Fin (k+1) → TorusFirstTreesPlanarInput) (x : HexCoord) :
    x ∈ physicalT3NativeUVPlanarCells U ↔ ∃ v, ∃ h : Bool, (x,h) ∈ (U v).support := by
  constructor
  · intro h
    obtain ⟨⟨a,c⟩, ha, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ha
    exact ⟨v, c, hv⟩
  · rintro ⟨v,c,h⟩
    exact Finset.mem_image.mpr ⟨(x,c), Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, h⟩, rfl⟩

theorem physicalT3_nativeUVPlanarCells_ordinary {k : ℕ} (U : Fin (k+1) → RGPlanarPattern)
    (tag : Fin (k+1) → Bool) :
    physicalT3NativeUVPlanarCells (fun v => .inl (U v)) =
      witnessFirstStepPlanarVacuumCells ⟨k, fun v => (U v, tag v)⟩ := rfl

/-- Root one native planar cutoff-zero vacuum history at cell zero,
apportioning by the number of distinct planar cells. The divisor is
formed before projection and can therefore be used on the long and
omitted planar rows as well as on embedded short footprints. -/
@[expose] def physicalT3NativeUVPlanarRootedRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) {k : ℕ}
    (U : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory U) : ℂ :=
  if 0 ∈ physicalT3NativeUVPlanarCells U then
    physicalT3NativeUVPlanarRow D β ξ w f U h / ((physicalT3NativeUVPlanarCells U).card : ℂ)
  else 0

/-- The independently contracted planar ultraviolet vacuum coefficient.
The index starts at the unary connected order, with one original
connected factorial already included in each row. -/
@[expose] def physicalT3NativeUVPlanarOrder
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => ∑' a : Σ U : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory U,
      physicalT3NativeUVPlanarRootedRow D β ξ w f a.1 a.2

/-- The planar UV bulk coefficient comes from an absolutely summable
series on the independent source-free planar carrier with its own
root divisor. The joint bound controls the sum of the norms of the
order coefficients on the supplied member. -/
theorem physicalT3_nativeUVPlanarOrders_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support p : ℝ} (hSupport : 0 < support) (hp : 0 < p) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let f := physicalVacuumNativeLatticeRow (P.fast i) z (P.O i z) 0
    let order := physicalT3NativeUVPlanarOrder D β ξ i.val f
    Summable (fun k => ‖order k‖) ∧ (∑' k, ‖order k‖) ≤ C := by
  obtain ⟨cap, hcap, hData⟩ := physicalT3_nativeUVPlanarSeries_on_member F hexistence hparity hSupport hp
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hs hPressure
  obtain ⟨μ, σ, C, hμ, hσ, hC, hData⟩ := hData P hs hPressure
  refine ⟨C, hC, ?_⟩
  filter_upwards [hData] with β hData
  intro D hβ ξ hξ Q i z f order
  let I (k : ℕ) := Σ U : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory U
  let row (k : ℕ) (a : I k) := physicalT3NativeUVPlanarRootedRow D β ξ i.val f a.1 a.2
  have hMass := hData hβ ξ hξ Q i z 0
  dsimp only at hMass
  have hBound : (∑' a : Σ k, I k, ENNReal.ofReal ‖row a.1 a.2‖) ≤ ENNReal.ofReal C := by
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans hMass
    have hRoot := physicalT3_nativeUVPlanarCells_mem_iff a.2.1 (0 : HexCoord)
    by_cases ha : 0 ∈ physicalT3NativeUVPlanarCells a.2.1
    swap
    · have hNo := mt hRoot.mpr ha
      rw [ite_eq_right hNo]
      simp [row, physicalT3NativeUVPlanarRootedRow, ha]
    rw [ite_eq_left (hRoot.mp ha)]
    apply ENNReal.ofReal_le_ofReal
    have hn : 1 ≤ ((physicalT3NativeUVPlanarCells a.2.1).card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr ⟨0, ha⟩
    rw [show row a.1 a.2 = _ from ite_eq_left ha, norm_div, Complex.norm_natCast]
    apply (div_le_self (norm_nonneg _) hn).trans
    apply le_mul_of_one_le_left (norm_nonneg _)
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · exact Finset.one_le_prod₀ fun v _ => Real.one_le_exp (mul_nonneg hσ.le (Nat.cast_nonneg _))
    · unfold vacuumBarePlanarLineWeight vacuumCoordinateLineWeight
      exact Finset.one_le_prod₀ fun _ _ => Real.one_le_exp (mul_nonneg hμ.le (Real.sqrt_nonneg _))
  rw [ENNReal.tsum_sigma'] at hBound
  have hAbs (k : ℕ) : Summable (fun a : I k => ‖row k a‖) := by
    have hfin : (∑' a : I k, ENNReal.ofReal ‖row k a‖) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum k).trans hBound)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfin
  have hOrd (k : ℕ) : ENNReal.ofReal ‖order (k+1)‖ ≤ ∑' a : I k, ENNReal.ofReal ‖row k a‖ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hAbs k)]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hAbs k))
  have hFin : (∑' k, ENNReal.ofReal ‖order k‖) ≤ ENNReal.ofReal C := by
    rw [tsum_eq_zero_add' ENNReal.summable, show order 0 = 0 from rfl,
      norm_zero, ENNReal.ofReal_zero, zero_add]
    exact (ENNReal.tsum_le_tsum hOrd).trans hBound
  have hSum : Summable (fun k => ‖order k‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFin)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hSum] at hFin
  refine ⟨hSum, ?_⟩
  have hnonneg : 0 ≤ ∑' k, ‖order k‖ := tsum_nonneg fun _ => norm_nonneg _
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_le_of_le_ofReal hC.le hFin

end

end TiltedIsing.Impl.RG.Packet3
