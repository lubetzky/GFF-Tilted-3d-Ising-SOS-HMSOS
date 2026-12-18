-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSingletonWindowAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # The bare planar vacuum mass for every positive source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- Absolute mass of the full bare vacuum carrier, with every source allocation
and relative image included. The order-independent activity reserve absorbs
the incidence counts using the factorial in the original row. -/
theorem physicalVacuumBarePlanarCutoff_allWordMass_of_rootedReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge)
    {δ v R : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hR : 0 ≤ R) (Pline : ℝ≥0∞) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let line := vacuumPlanarAbsorbedLine f
    let A P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let reserve P := ENNReal.ofReal (Real.exp (δ * P.edges.card)) * A P
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x : HexVertex, (∑' P, if x ∈ P.support then reserve P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) P.support else 0) ≤ ENNReal.ofReal R) →
    4 * (Pline * ENNReal.ofReal R / ENNReal.ofReal v) ≤ 1/4 →
    let I := Σ k, VacuumPositivePlanarCutoffHistory T e k
    let row (i : I) := physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e
      i.2.1 i.2.2.1 i.2.2.2 j
    Summable (fun i => ‖row i‖) ∧ (∑' i, ‖row i‖) ≤ 2*R * ((2 * max 1 δ⁻¹)/a)^(n+1) := by
  intro f line A reserve hline hroot hbranch I row
  let J k (owner : Fin (n+1) → Fin (k+1)) :=
    Σ p : VacuumPlanarTuple T e owner, VacuumBarePlanarHistory p.val.1
  have hCoeff : 0 < a^(n+1) := pow_pos ha _
  let F (i : I) := ((a^(n+1) : ℝ) : ℂ) * row i
  have hgeom (k : ℕ) (o : Fin (n+1) → Fin (k+1)) :
      (∑' i : J k o, ENNReal.ofReal ‖F ⟨k,o,i⟩‖) ≤
        ENNReal.ofReal (R * (max 1 δ⁻¹)^(n+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := vacuumTreeSplit_planarAllocated_mass_le_of_tupleBounds T e o
      (fun p i => F ⟨k,o,p,i⟩) A line hδ
      (fun p => physicalVacuumBarePlanarCutoff_orderedTupleBound_of_localMass
        Q S O j K hK u W B hGram L M m a hm ha ha₁ hdet hlocal hmass e k o p)
    have hmass := vacuumTreeSplit_fixedOwner_rootedOrder_le k (o 0)
      TorusFirstTreesPlanarInput.support reserve line
      (fun x y => by dsimp only [line,vacuumPlanarAbsorbedLine]; rw [add_comm])
      v hv Pline (ENNReal.ofReal R) hline hroot (blackVertex (e 0).1)
    rw [ENNReal.tsum_sigma']
    refine h.trans ((mul_le_mul_of_nonneg_right (hmass.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left' hbranch k) bot_le)) bot_le).trans ?_)
    have hquarter : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      simp
    rw [hquarter, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/4)]
    have hfac : 0 ≤ sourceAllocationFactor o := by unfold sourceAllocationFactor; positivity
    rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    have hp : δ⁻¹ ^ n ≤ (max 1 δ⁻¹)^(n+1) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left ..) (Nat.le_succ _))
    calc
      _ = (R * (1/4)^k * sourceAllocationFactor o) * δ⁻¹ ^ n := by ring
      _ ≤ (R * (1/4)^k * sourceAllocationFactor o) * (max 1 δ⁻¹)^(n+1) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨hsum,hbound⟩ := vacuumSigmaAllocatedOrders_norm_le J F hR
    (zero_le_one.trans (le_max_left _ _)) hgeom
  have hnorm (i : I) : ‖F i‖ = a^(n+1) * ‖row i‖ := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCoeff.le]
  refine ⟨(summable_mul_left_iff hCoeff.ne').mp (hsum.congr hnorm),?_⟩
  have hreal : a^(n+1) * (∑' i, ‖row i‖) ≤ 2*R*(2*max 1 δ⁻¹)^(n+1) := by
    simp_rw [hnorm] at hbound
    rwa [tsum_mul_left] at hbound
  exact ((le_div_iff₀' hCoeff).mpr hreal).trans_eq (by rw [div_pow]; ring)

end TiltedIsing.Impl.RG.Packet3

