-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarEndpointReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortRestartCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorCutoffRecord
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- The selected member supplies an absolute sum of the bare planar
shell-zero chart with simultaneous primitive-size and tree-length
reserves. These estimates precede the torus, twist and source word. -/
theorem physicalFieldBarePlanarSmoothChart_lengthMass_of_memberCaps
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support extBound ρ : ℝ} (hSupp : 0 < support) (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax σ τ C D₀ : ℝ, 0 < κMax ∧ 0 < σ ∧ 0 < τ ∧ 0 < C ∧ 0 < D₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
        ∀ (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i),
        ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κMax →
        ∀ {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          physicalFieldBarePlanarSmoothLengthBound D β ξ (P.cut i).cutoff.weights G S (P.O i z)
            e κ ρ s.val σ τ hρ s.property (D₀ * C^(n+1)) := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨capM,hcapM,hchart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound support p hSupp hp
  obtain ⟨capF,hcapF,hfast⟩ := physicalVacuumNativeLatticeRows_weightedMass_of_supportBound support hSupp
  obtain ⟨capR,R₀,rateR,hcapR,hR₀,hRateR,hrecv⟩ :=
    physicalT3_uvShortSmooth_restartCaps_of_supportBound (W := W) hSupp hExt hρ hp
  refine ⟨min (1/8) (min capM (min capF capR)),
    lt_min (by norm_num) (lt_min hcapM (lt_min hcapF hcapR)), ?_⟩
  intro s b P hs hExtP
  have hs₈ : s.val ≤ 1/8 := hs.trans (min_le_left _ _)
  have hcaps := hs.trans (min_le_right _ _)
  have hcapFR := hcaps.trans (min_le_right _ _)
  obtain ⟨m,_,hm,hmSmall,_,hchart⟩ := hchart P.C s (hcaps.trans (min_le_left _ _))
  obtain ⟨μ,M,hμ,hM,hfast⟩ := hfast P.C s (hcapFR.trans (min_le_left _ _))
  obtain ⟨hprice,hrecv⟩ := hrecv P (hcapFR.trans (min_le_right _ _)) hExtP
  let v := Real.sqrt s.val
  have hv : 0 < v := Real.sqrt_pos.2 s.property
  let θ := p / 64
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let τ := min θ (μ/(2*v))
  have hτ : 0 < τ := lt_min hθ (by positivity)
  let κMax := min rateR (min θ (μ/(4*v)))
  have hκMax : 0 < κMax := lt_min hRateR (lt_min hθ (by positivity))
  let R := 2*R₀*P.C.externalMass
  have hR : 0 ≤ R := by dsimp only [R]; positivity [P.C.externalMass_pos]
  let t := 2*R*ρ*v * Real.exp 1
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have htPrice : 2*R*ρ*v * (4*Real.exp 4) ≤ p/32 := by
    have hκ₀ : (0:ℝ)*v ≤ p/128 := by rw [zero_mul]; positivity
    have h := hprice 0 hκ₀
    calc
      _ = (4*R₀*P.C.externalMass*ρ*v) * (4*Real.exp 4) := by
        dsimp only [R]
        ring
      _ ≤ _ := by simpa only [mul_zero, zero_mul, add_zero, v] using h
  have hExp : 2*Real.exp 1 ≤ 4*Real.exp 4 := by
    have h := Real.exp_le_exp.mpr (show (1:ℝ) ≤ 4 by norm_num)
    linarith only [h, Real.exp_pos 4]
  have htSmall : 2 * t ≤ p/32 := by
    calc
      2*t = (2*R*ρ*v) * (2*Real.exp 1) := by dsimp only [t]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hExp (by positivity)).trans htPrice
  have hbudget : θ + θ + 2*t + 2*θ ≤ p/8 := by dsimp only [θ]; linarith only [htSmall,hp]
  let G₀ := 8 * Real.exp 2 * M
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
  obtain ⟨u,a,d,hu,ha,ha₁,hd,hbranch,L,Mpatch,activity⟩ :=
    physicalFieldBarePlanar_rootedActivity_of_packetOneEnvelopes F hexistence hparity
      (C₀ := P.C) (fun i : W.weights => i.val) hp hG₀ hm hmSmall
      (show 0 ≤ p/8 by positivity) le_rfl (fun i => hpressure i.val i.property)
  have hC : 0 < 2*max 1 θ⁻¹/a :=
    div_pos (mul_pos zero_lt_two (zero_lt_one.trans_le (le_max_left _ _))) ha
  have hD₀ : 0 < 2*d/s.val^2 := div_pos (mul_pos zero_lt_two hd) (pow_pos s.property 2)
  refine ⟨κMax,θ,τ,2*max 1 θ⁻¹/a,2*d/s.val^2,hκMax,hθ,hτ,hC,hD₀,?_⟩
  refine activity.mono ?_
  intro β activity D hβ ξ hξ Q T G i S hS κ hκ hκMax' n e
  cases S with
  | mk V z discarded order J time scale hscale =>
    change V = P.fast i at hS
    subst V
    intro z'
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,time,scale,hscale⟩
    let O := P.O i z
    let K := P.K i
    have hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement (P.fast i) z x :=
      P.covariance_eq i z
    have hw : (P.fast i).source.chart = kasteleynFamilyChart i.val := rfl
    have hsupport : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support := (P.support_eq i).le
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    obtain ⟨hlocal,hmass,_⟩ := hchart i.val (P.fast i) z O K hw hsupport rfl hO hK
    obtain ⟨habs,hfastMass⟩ := hfast i.val (P.fast i) z O K hw hsupport rfl hO hK 0
    obtain ⟨white,black,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu z
    obtain ⟨hDet,hActivity⟩ := activity hβ ξ hξ Q i K z (P.weight_eq i) white black hGram
    have hMassExt := FirstStepFamilyData.one_le_externalMass_of_profile K z
      (fun k => by rw [P.weight_eq i]; exact P.external_eq i z k)
    have hR₀R : R₀ ≤ R := by
      dsimp only [R]
      nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hMassExt),hR₀]
    have hGrid f := (hrecv i z f T G.twist (κ*v) (mul_nonneg hκ hv.le)
      (mul_le_mul_of_nonneg_right (hκMax'.trans (min_le_left _ _)) hv.le)).trans hR₀R
    let c := κ * Real.sqrt 2 + τ
    have hSqrt₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    have hκθ := hκMax'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hκμ := (le_div_iff₀ (show 0 < 4*v by positivity)).mp
      (hκMax'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hτμ := (le_div_iff₀ (show 0 < 2*v by positivity)).mp
      (show τ ≤ μ/(2*v) from min_le_right _ _)
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hcθ : c ≤ 3*θ := by
      have h := mul_le_mul_of_nonneg_left hSqrt₂ hκ
      dsimp only [c]
      linarith only [h, hκθ, (show τ ≤ θ from min_le_left _ _)]
    have hcμ : c * v ≤ μ := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt₂ hκ) hv.le
      dsimp only [c]
      nlinarith only [h,hκμ,hτμ]
    have hcSize : c^2 * s.val / (2*θ) ≤ θ := by
      apply (div_le_iff₀ (show 0 < 2*θ by positivity)).mpr
      calc
        _ ≤ (3*θ)^2 * (1/8) := mul_le_mul (pow_le_pow_left₀ hc hcθ _) hs₈ s.property.le (sq_nonneg _)
        _ ≤ _ := by nlinarith only [sq_nonneg θ]
    have hLine x := vacuumPlanarAbsorbedWeightedLine_row_le
      (physicalVacuumNativeLatticeRow S.family S.member O 0) hcμ habs hfastMass x
    have hWeight : (P.cut i).cutoff.weights = K.weights := by
      change (P.cut i).cutoff.weights = (P.K i).weights
      rw [P.cut_eq i, P.weight_eq i]
      rfl
    rw [hWeight]
    unfold physicalFieldBarePlanarSmoothLengthBound
    have h := physicalFieldBarePlanarSmoothChart_series_lengthMass_le_of_rootedReserve Q G S O hO
      K hK u white black hGram L (Mpatch i) m a hm ha ha₁ hDet (hlocal 0) (hmass 0)
      e (κ := κ) (ρ := ρ) (s := s.val) (R := R) (δ := θ) (σ := θ) (τ := τ) (θ := θ)
      (v := (p/4)/16) (R₀ := d) hκ hρ s.property hR hθ hθ.le hτ.le
      hθ (by positivity : 0 < (p/4)/16) hd.le (ENNReal.ofReal G₀)
      hGrid hLine (by
        intro x
        refine (ENNReal.tsum_le_tsum (fun P => ?_)).trans (hActivity x)
        split
        · exact mul_le_mul_of_nonneg_right
            (physicalFieldBarePlanar_endpointReserve_le_of_sizeBudget P _
              (σ := θ) (δ := θ) (θ := θ) (u := c^2*s.val/(2*θ)) (t := t)
              (budget := p/8) hθ.le hcSize hbudget) bot_le
        · exact le_rfl) hbranch
    exact ⟨h.1, h.2.trans_eq (mul_div_right_comm _ _ _)⟩

end TiltedIsing.Impl.RG.Packet3
