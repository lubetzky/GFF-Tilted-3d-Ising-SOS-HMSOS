-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitOmittedSelected
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # Joint mass of the omitted planar endpoints -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped ENNReal

/-- Sum the named omitted planar rows over all connected orders and
allocations. The first omitted endpoint pays the winding factor. -/
theorem physicalVacuumTreeSplit_omitted_jointMass_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ L d c : ℝ, 0 < L ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (r : ℝ) (i : ι)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = weight i → cut.cutoff.weights = K.weights →
          S.family.source.chart = kasteleynFamilyChart (weight i) →
          firstStepFamilyMovingSupportConstant S.family.source ≤ B →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ {E : Finset CoefficientRgEdge} {n : ℕ} (word : Fin (n+1) → E),
            let I (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :=
              VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner
            let row (i : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) :=
              physicalVacuumTreeSplitRow D β ξ hT G cut S O r word (.omitted i.2.1 i.2.2)
            Summable (fun i => ‖row i‖) ∧
              (∑' i, ‖row i‖) ≤ (4*d) * (2*L)^(n+1) *
                Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2))) := by
  obtain ⟨cap,hcap,hbound⟩ :=
    physicalVacuumTreeSplit_omitted_allocated_mass_of_supportBound_and_externalInputs
      F hexistence hparity weight B p hB hp hpressure
  obtain ⟨c,hc,hRate⟩ := vacuumTreeSplit_endpointSizeRate_common F (div_pos hp (by norm_num : (0 : ℝ) < 16))
  refine ⟨min cap 1,lt_min hcap one_pos,?_⟩
  intro C s hs
  obtain ⟨a,d,ha,_,hd,hchart⟩ := hbound C s (hs.trans (min_le_left _ _))
  let δ := (p/16)⁻¹
  let L := max 1 δ / a
  have hL : 0 < L := div_pos (zero_lt_one.trans_le (le_max_left _ _)) ha
  refine ⟨L,d,c,hL,hd,hc,?_⟩
  filter_upwards [hchart] with β hchart
  intro D hβ ξ hξ Q T hT G cut S O r i K hw hweight hchart' hB' hFs hO hK E n word I row
  let g := min D.cstar (18*D.shapeConstant)⁻¹
  let decay := Real.exp (-(p/16)*g*(T.scale : ℝ))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hpow : δ^n ≤ (max 1 δ)^(n+1) := by
    calc
      _ ≤ (max 1 δ)^n := pow_le_pow_left₀ hδ (le_max_right _ _) _
      _ ≤ _ := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hrate (k : ℕ) (o : Fin (n+1) → Fin (k+1)) :
      (∑' z : I k o, ENNReal.ofReal ‖row ⟨k,o,z⟩‖) ≤
        ENNReal.ofReal (((2*d)*decay) * L^(n+1) * (1/4)^k * sourceAllocationFactor o) := by
    have h := hchart hβ ξ hξ Q hT G cut S O r i K hw hweight hchart' hB' hFs hO hK word o
    refine h.trans ?_
    have hq : (1/4 : ℝ≥0∞)^k = ENNReal.ofReal ((1/4 : ℝ)^k) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp
    have hsf : 0 ≤ sourceAllocationFactor o := by unfold sourceAllocationFactor; positivity
    rw [hq, ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change decay / a^(n+1) * (2*(d*(1/4)^k) * (δ^n * sourceAllocationFactor o)) ≤ _
    calc
      _ ≤ decay / a^(n+1) * (2*(d*(1/4)^k) * ((max 1 δ)^(n+1) * sourceAllocationFactor o)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hsf)
          (by positivity)) (by unfold decay; positivity)
      _ = _ := by unfold L; rw [div_pow]; ring
  have h := vacuumSigmaAllocatedOrders_norm_le I row
    (mul_nonneg (by positivity) (Real.exp_nonneg _)) hL.le hrate
  have hN : (1 : ℝ) ≤ (T.scale : ℝ) := by
    exact_mod_cast T.scale.pos
  have hs₀ : 0 ≤ s.val/2 := (div_pos s.property (by norm_num)).le
  have hs₁ : s.val/2 ≤ 1 := by
    have h := hs.trans (min_le_right _ _)
    linarith
  refine ⟨h.1,h.2.trans ?_⟩
  calc
    _ = (4*d)*(2*L)^(n+1)*decay := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hRate β hβ T hN _ hs₀ hs₁) (by positivity)

end TiltedIsing.Impl.RG.Packet3

