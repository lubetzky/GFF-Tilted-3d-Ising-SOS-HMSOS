-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOmittedCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries

/-! # Sum the omitted ultraviolet rows before subtracting the cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- The first omitted endpoint supplies the size decay after summing all
connected orders and all labelled allocations at one cutoff. The constants
use only the reserved rooted activity and source radius. -/
theorem physicalT3_nativeUV_omittedCutoff_jointMass_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (hweight : cut.cutoff.weights = K.weights)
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
    {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ)
    {v : ℝ} (hv : 0 < v) (G₀ : ℝ≥0∞) (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (hline : ∀ x, (∑' y, vacuumPlanarAbsorbedLine
      (physicalVacuumNativeLatticeRow S.family S.member O j) x y) ≤ G₀)
    (hactivity : ∀ x, (∑' p : TorusFirstTreesPlanarInput,
      if x ∈ p.support then
        (ENNReal.ofReal (Real.exp (δ * p.edges.card)) *
          (ENNReal.ofReal (Real.exp (σ * p.edges.card)) *
            ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p)) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ ENNReal.ofReal B₀)
    (hbranch : 4 * (G₀ * ENNReal.ofReal B₀ / ENNReal.ofReal v) ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} {n : ℕ} (word : Fin (n+1) → E) :
    let I (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :=
      VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner
    let row (z : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) :=
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ word)
        z.2.1 z.2.2.1 z.2.2.2.1 j
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤
      2 * (B₀ * Real.exp (-σ*g*(T.scale : ℝ))) * (2 * (max 1 δ⁻¹ / a))^(n+1) := by
  intro I row g
  let decay := Real.exp (-σ*g*(T.scale : ℝ))
  let L₀ := max 1 δ⁻¹ / a
  have hrate (k : ℕ) (o : Fin (n+1) → Fin (k+1)) :
      (∑' z : I k o, ENNReal.ofReal ‖row ⟨k,o,z⟩‖) ≤
        ENNReal.ofReal (B₀ * decay * L₀^(n+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := physicalT3_nativeUV_omittedCutoff_mass_le_of_rootedActivity Q hT cut S O j
      K hK hweight u W B hGram L M m a hm ha ha₁ hdet hlocal hmass word o hσ hδ hv G₀
      (ENNReal.ofReal B₀) hline hactivity
    refine h.trans ?_
    have hgrowth := pow_le_pow_left' hbranch k
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrowth bot_le) bot_le) bot_le)
    have hq : (1/4 : ℝ≥0∞)^k = ENNReal.ofReal ((1/4 : ℝ)^k) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp
    have hsf : 0 ≤ sourceAllocationFactor o := by unfold sourceAllocationFactor; positivity
    have hδ' : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    have hp : δ⁻¹^n ≤ (max 1 δ⁻¹)^(n+1) := by
      calc
        _ ≤ (max 1 δ⁻¹)^n := pow_le_pow_left₀ hδ' (le_max_right _ _) _
        _ ≤ _ := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hDecayDiv : 0 ≤ Real.exp (-σ*g*(T.scale : ℝ)) / a^(n+1) :=
      div_nonneg (Real.exp_nonneg _) (pow_nonneg ha.le _)
    rw [hq, ← ENNReal.ofReal_mul hB₀, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hDecayDiv]
    apply ENNReal.ofReal_le_ofReal
    change decay / a^(n+1) * (B₀*(1/4)^k * (δ⁻¹^n * sourceAllocationFactor o)) ≤ _
    calc
      _ ≤ decay / a^(n+1) * (B₀*(1/4)^k * ((max 1 δ⁻¹)^(n+1) * sourceAllocationFactor o)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp hsf) (by positivity)) hDecayDiv
      _ = _ := by dsimp only [L₀]; rw [div_pow]; ring
  exact vacuumSigmaAllocatedOrders_norm_le I row
    (mul_nonneg hB₀ (Real.exp_nonneg _)) (div_nonneg (by positivity) ha.le) hrate

end TiltedIsing.Impl.RG.Packet3
