-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootedRows
import Mathlib.Tactic

/-! # The initial native vacuum on the source-free rooted history mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

noncomputable section

/-- The weighted tuple bound on the original unmarked site histories
gives summable connected orders and an exact nonvanishing initial
vacuum on the same packet. The free jet determinant is retained in
the unnormalized scalar. -/
theorem physicalT3_nativeUVVacuum_nonzero_on_member_of_rootedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hz : hf ▸ frame.member = z) (r : ℝ) (hr : r ≠ 0)
    (activity : RGTorusPattern T → ℝ≥0∞)
    (line : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x y, line x y = line y x) (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hrooted : ∀ x, firstTreePatternSeries (fun p : RGTorusPattern T =>
      torusFirstTreesInputSupport (F := ∅) (.inl p)) activity line x ≤ D) :
    let O := P.O i z
    let cut := P.cut i
    let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let inputs {k : ℕ} (p : Fin (k+1) → RGTorusPattern T) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (p v)
    let I (k : ℕ) (p : Fin (k+1) → RGTorusPattern T) :=
      TorusFirstStepBBFCoordinateIndex (d := 0) (firstTreeInputWordFamily (physicalTorusOuterWords (inputs p)))
        (fun j => (firstTreeInputSlotLabel (physicalTorusOuterWords (inputs p)) j).2 != 0)
    let row (k : ℕ) (p : Fin (k+1) → RGTorusPattern T) (h : I k p) :=
      physicalTorusOuterHistoryRow F β ξ hT cut G.twist 0 C 0 ∅ ⟨inputs p, h⟩
    (∀ k p, (∑' h, ENNReal.ofReal ‖row k p h‖) ≤
      firstTreePatternTupleWeight (fun p : RGTorusPattern T => torusFirstTreesInputSupport (F := ∅) (.inl p))
        activity line p / ((k+1).factorial : ℝ≥0∞)) →
    let factor := physicalTorusUVJetFactor G frame O 0
    (∀ a, factor a ≠ 0) →
    let order := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    Summable (fun k => ‖order k‖) ∧
      grassmannScalarPart G.modes UV = (∏ a, factor a) * Complex.exp (∑' k, order k) ∧
      grassmannScalarPart G.modes UV ≠ 0 := by
  intro O cut C inputs I row hTuple factor hFactor order UV
  let Q := HexCoord ⧸ rgPeriodLattice T.basis
  let R : Finset (QuotientHexVertex (rgPeriodLattice T.basis)) := {(0, false), (0, true)}
  let footprint (k : ℕ) (p : Fin (k+1) → RGTorusPattern T) :=
    witnessFirstStepVacuumCells (T := T) ⟨k, inputs p⟩
  let rooted (k : ℕ) (p : Fin (k+1) → RGTorusPattern T) (h : I k p) :=
    if (0 : Q) ∈ footprint k p then row k p h / ((footprint k p).card : ℂ) else 0
  have hmass :
      (∑' a : Σ k, Σ p, I k p, ENNReal.ofReal ‖rooted a.1 a.2.1 a.2.2‖) ≤
        D * (R.card : ℝ≥0∞) := by
    simpa only [one_mul] using vacuumRootedHistory_mass_le_of_tupleBounds
      (fun p : RGTorusPattern T => torusFirstTreesInputSupport (F := ∅) (.inl p)) R
      activity line hsymm D 1 hrooted I rooted
      (by
        intro k p
        have he : (0 : Q) ∈ footprint k p ↔
            ∃ v, ∃ a ∈ R, a ∈ torusFirstTreesInputSupport (inputs p v) :=
          physicalT3_nativeUVRoot_mem_iff ⟨k, inputs p⟩ 0
        by_cases hp : (0 : Q) ∈ footprint k p
        · have hroot : ∃ v, ∃ a ∈ R, a ∈ torusFirstTreesInputSupport (F := ∅) (.inl (p v)) :=
            he.mp hp
          rw [ite_eq_left hroot, one_mul]
          refine (ENNReal.tsum_le_tsum fun h => ENNReal.ofReal_le_ofReal ?_).trans (hTuple k p)
          have hcard : 1 ≤ ((footprint k p).card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨0, hp⟩)
          rw [show rooted k p h = row k p h / ((footprint k p).card : ℂ) from ite_eq_left hp,
            norm_div, Complex.norm_natCast]
          exact div_le_self (norm_nonneg _) hcard
        · have hroot : ¬ ∃ v, ∃ a ∈ R, a ∈ torusFirstTreesInputSupport (F := ∅) (.inl (p v)) :=
            fun h => hp (he.mpr h)
          simp only [ite_eq_right hroot, rooted, ite_eq_right hp, norm_zero, ENNReal.ofReal_zero,
            tsum_zero, le_refl])
  have hOrder (k : ℕ) :
      order (k+1) = (rgTorusVolume T : ℂ) * ∑ p, ∑ h, rooted k p h :=
    physicalT3_nativeUVVacuumOrder_eq_rootedRows_on_member P i z F β hβ ξ hξ hT G frame hf hz r hr k
  have hnorm (k : ℕ) : ENNReal.ofReal ‖order (k+1)‖ ≤
      (rgTorusVolume T : ℝ≥0∞) * ∑' a : Σ p, I k p, ENNReal.ofReal ‖rooted k a.1 a.2‖ := by
    rw [hOrder, norm_mul, Complex.norm_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.tsum_sigma', tsum_fintype]
    apply mul_le_mul_of_nonneg_left _ bot_le
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply Finset.sum_le_sum
    intro p _
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  have hz₀ : order 0 = 0 := by
    unfold order physicalTorusUVSiteLogOrder firstSourceOrdinaryLogCoefficient
    simp
  have hsum : (∑' k, ENNReal.ofReal ‖order k‖) ≤ (rgTorusVolume T : ℝ≥0∞) * (D * (R.card : ℝ≥0∞)) := by
    rw [tsum_eq_zero_add' ENNReal.summable, hz₀, norm_zero, ENNReal.ofReal_zero, zero_add]
    rw [ENNReal.tsum_sigma'] at hmass
    refine (ENNReal.tsum_le_tsum hnorm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hmass bot_le
  have hs : Summable (fun k => ‖order k‖) := by
    have hfinite : (rgTorusVolume T : ℝ≥0∞) * (D * (R.card : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hD (ENNReal.natCast_ne_top _))
    have h := ENNReal.summable_toReal (ne_top_of_le_ne_top hfinite hsum)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  have hVac := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G frame O cut r
    G.sites 0 (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 hFactor hs
  simp only [ite_true] at hVac
  refine ⟨hs, hVac, ?_⟩
  rw [show grassmannScalarPart G.modes UV = (∏ a, factor a) * Complex.exp (∑' k, order k) from hVac]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => hFactor a) (Complex.exp_ne_zero _)

end

end TiltedIsing.Impl.RG.Packet3
