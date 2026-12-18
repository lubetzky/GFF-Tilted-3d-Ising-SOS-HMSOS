-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSector
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeInputCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeChartCaps
import Mathlib.Tactic

/-! # The long and exceptional native torus sums on the small chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped Classical ENNReal

/-- Absolute long-torus and exceptional cutoff sums on one common
small physical chart. The rows retain their original determinants. -/
@[expose] def PhysicalVacuumNativeTorusWindingAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (N : ℕ) (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x})
    (B lo p C₀ L₀ c₀ : ℝ) : Prop :=
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        {T : RGTorusShape} (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
        (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
        (hangle : d ≤ liquidRootAngle₁ w / 4)
        (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
      p ≤ freeDimerPressure w →
      S.family.source.chart = kasteleynFamilyChart w →
      (sourceFastSetup S.family S.member).mu = kasteleynSymbol w →
      firstStepFamilyMovingSupportConstant S.family.source ≤ B →
      S.family.s₀ = s → S2PhysicalChart S.family S.member O →
      (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
      firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d →
      d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi →
      ∀ (cut : TorusFirstStepCutoff), cut.cutoff = firstParametersCutoff w d hd hangle →
      6*d < ‖liquidRootPlus w - liquidRootMinus w‖ →
      lo ≤ (T.scale : ℝ) * (s.val / 2) →
      G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
      ∀ r : ℝ, r ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (m : ℕ) (e : Fin (m+1) → E) (j : Fin 2),
        let long (i : PhysicalVacuumLongTorusIndex D hT e) :=
          physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
            (.longTorus j ⟨i.2.1,i.2.2.val.1,i.2.2.val.2⟩ i.2.2.property)
        let exceptional (i : PhysicalVacuumExceptionalTorusIndex D T e) :=
          physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r e i.2.1 j i.2.2
        let cap := (C₀ * L₀^(m+1)) * Real.exp (-c₀ * Real.sqrt ((T.scale : ℝ) * (s.val / 2)))
        (Summable (fun i => ‖long i‖) ∧ (∑' i, ‖long i‖) ≤ cap) ∧
        (Summable (fun i => ‖exceptional i‖) ∧ (∑' i, ‖exceptional i‖) ≤ cap)

/-- Select the physical torus covariance and the original entropy
patches on the same moving chart for the long and exceptional sums.
The long path and first exceptional endpoint each pay a winding rate. -/
theorem physicalVacuumNativeTorus_long_and_exceptional_of_supportBound_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {B lo p : ℝ} (hB : 0 < B) (hlo : 0 < lo) (hp : 0 < p) :
    ∃ cap > 0, ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ C₀ L₀ c₀ : ℝ, 0 < C₀ ∧ 0 < L₀ ∧ 0 < c₀ ∧
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
      PhysicalVacuumNativeTorusWindingAt D β hβ N₀ C s B lo p C₀ L₀ c₀ := by
  let H := max 1 F.shapeConstant
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let η := p/16
  have hη : 0 < η := by unfold η; positivity
  let σ := p/8
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨cap,hcap,hInputs⟩ := physicalVacuumNativeTorus_inputs_of_supportBound hB hH hlo hη
  refine ⟨min cap 1,lt_min hcap one_pos,?_⟩
  intro C s hs
  obtain ⟨M,L,b,hM,hL,hb,hInputs⟩ := hInputs C s (hs.trans (min_le_left _ _))
  let line := 32 * Real.exp 4 * L
  have hline₀ : 0 ≤ line := by unfold line; positivity
  obtain ⟨η',v,dm,a,hη',hv,hdm,ha,ha₁,hηeq,hbranch,hRoot⟩ :=
    vacuumTorusNativeChartCaps_of_externalInputs F hexistence hparity hp hM.le hline₀ hσ.le le_rfl
  change η' = η at hηeq
  obtain ⟨cE,hcE,hExceptional⟩ := vacuumTreeSplit_endpointSizeRate_common F hσ
  let c := min (b / Real.sqrt (s.val/2)) (σ/2)
  have hc : 0 < c := lt_min (div_pos hb (Real.sqrt_pos.mpr (div_pos s.property (by norm_num))))
    (div_pos hσ (by norm_num))
  have hcσ : 2*c ≤ σ := by have h := min_le_right (b / Real.sqrt (s.val/2)) (σ/2); linarith
  have hs₀ : 0 ≤ s.val/2 := (div_pos s.property (by norm_num)).le
  have hs₁ : s.val/2 ≤ 1 := by
    have h := hs.trans (min_le_right _ _)
    linarith
  have hcb : c * Real.sqrt (s.val/2) ≤ b :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (div_pos s.property (by norm_num)))).mp (min_le_left _ _)
  let cT := c * Real.sqrt (1/(24*H))
  have hcT : 0 < cT := mul_pos hc (Real.sqrt_pos.mpr (by positivity))
  let C₀ := 2*dm
  let L₀ := 2/a
  let c₀ := min cT cE
  refine ⟨C₀,L₀,c₀,mul_pos (by norm_num) hdm,div_pos (by norm_num) ha,lt_min hcT hcE,?_⟩
  filter_upwards [hRoot] with β hRoot
  intro D hβ
  obtain ⟨N,hRoot⟩ := hRoot hβ
  refine ⟨max N 1,?_⟩
  unfold PhysicalVacuumNativeTorusWindingAt
  intro ξ hξ Q T hT hN G S O w d hd hangle K hPressure hw hμ hB' hFs hO hK hd₀ hinside
    cut hcut hsep hSize hy₀ hy₁ hy₂ r hr E m e j long exceptional bound
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  obtain ⟨chart,hChart⟩ := hRoot ξ hξ Q hT ((le_max_left _ _).trans hN) w hPressure J
  have hShape : D.shapeConstant ≤ H := (F.shapeConstant_bound β hβ).trans (le_max_right 1 F.shapeConstant)
  obtain ⟨⟨hSpec,hRest⟩,_,_,hLine,_⟩ := hInputs G S O w d hd hangle K hw hμ hB' hFs hO hK
    hd₀ hinside cut hcut hsep ((D.bounded_shape T hT).trans hShape) hSize r hr j
  have hEq : cut.cutoff.weights = w := by rw [hcut]; rfl
  obtain ⟨hdet,hAct⟩ := hChart G.twist hy₀ hy₁ hy₂
  -- Rewrite the scalar coefficients only. The pressure matrix uses the selected weight.
  have hcoeff : vacuumTorusEndpointSplitMass Q hT (J := J) cut.cutoff.weights G.twist =
      vacuumTorusEndpointSplitMass Q hT (J := J) w G.twist := by rw [hEq]
  have hA : Real.sqrt ((η'/4)^2) ≤ η'/4 := by rw [Real.sqrt_sq (div_nonneg hη'.le (by norm_num))]
  have raw :
      (Summable (fun i => ‖long i‖) ∧ (∑' i, ‖long i‖) ≤
        C₀ * L₀^(m+1) * Real.exp (-c * (Real.sqrt (1/(24*H)) * Real.sqrt ((T.scale : ℝ)*(s.val/2))))) ∧
      (Summable (fun i => ‖exceptional i‖) ∧ (∑' i, ‖exceptional i‖) ≤
        C₀ * L₀^(m+1) * Real.exp (-σ * min D.cstar (18*D.shapeConstant)⁻¹ * (T.scale : ℝ))) := by
    exact physicalVacuumNativeTorus_long_and_exceptional_of_rowCaps Q hT G cut S O
      w d hd hangle hw hd₀ hO hinside hcut hsep r hr e j chart hy₀ hy₁ hy₂
      hη' (sq_nonneg (η'/4)) hA hM.le ha ha₁ hc.le hcσ hs₀ hs₁ hShape hv (ENNReal.ofReal line) dm hdm.le
      hSpec (by rw [hηeq]; exact hRest) (by simpa only [hcoeff] using hdet)
      (hLine (c*Real.sqrt (s.val/2)) (mul_nonneg hc.le (Real.sqrt_nonneg _)) hcb)
      (hLine 0 le_rfl hb.le) (by simpa only [hcoeff] using hAct) hbranch
  obtain ⟨hTorus,hEx⟩ := raw
  have hRate (x : ℝ) (hx : c₀ ≤ x) :
      Real.exp (-x * Real.sqrt ((T.scale : ℝ) * (s.val/2))) ≤
        Real.exp (-c₀ * Real.sqrt ((T.scale : ℝ) * (s.val/2))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) (Real.sqrt_nonneg _))
  have hN' : (1 : ℝ) ≤ (T.scale : ℝ) :=
    by exact_mod_cast ((le_max_right N 1).trans hN)
  have hScale : 0 ≤ C₀ * L₀^(m+1) :=
    mul_nonneg (mul_nonneg (by norm_num) hdm.le) (pow_nonneg (div_nonneg (by norm_num) ha.le) _)
  have hLongRate : Real.exp (-c * (Real.sqrt (1/(24*H)) * Real.sqrt ((T.scale : ℝ)*(s.val/2)))) ≤
      Real.exp (-c₀ * Real.sqrt ((T.scale : ℝ)*(s.val/2))) := by
    rw [show -c * (Real.sqrt (1/(24*H)) * Real.sqrt ((T.scale : ℝ)*(s.val/2))) =
      -cT * Real.sqrt ((T.scale : ℝ)*(s.val/2)) by unfold cT; ring]
    exact hRate cT (min_le_left _ _)
  have hExRate := (hExceptional β hβ T hN' (s.val/2) hs₀ hs₁).trans (hRate cE (min_le_right _ _))
  exact ⟨⟨hTorus.1,hTorus.2.trans (mul_le_mul_of_nonneg_left hLongRate hScale)⟩,
    ⟨hEx.1,hEx.2.trans (mul_le_mul_of_nonneg_left hExRate hScale)⟩⟩

end TiltedIsing.Impl.RG.Packet3

