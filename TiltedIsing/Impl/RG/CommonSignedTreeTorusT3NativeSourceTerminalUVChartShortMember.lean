-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortRestartCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortChartCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortProjectedCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVStencilReserves
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortMemberRate
import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorCutoffRecord
import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Filter Lozenge Transfer Weak51
open scoped Classical ENNReal InnerProductSpace Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The selected member supplies the weighted short comparison on the
original planar lifts with a common winding rate before the source word. -/
theorem physicalT3_uvSmoothChart_shortNorm_le_of_memberCaps
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo extBound ρ : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax a δ rate : ℝ, 0 < κMax ∧ 0 < a ∧ a ≤ 1 ∧ 0 < δ ∧ 0 < rate ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 → G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (o : X[T] → HexCoord), (∀ q, (o q : X[T]) = q) →
        ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κMax →
        ∀ {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let cut := P.cut i
          let Γ := torusFirstStepModePeriodLattice T
          physicalT3_uvSmoothOriginalShortNormBound D β ξ hT G S O cut r o e κ ρ s.val hρ s.property
            (Real.exp (κ * Real.sqrt (s.val * quotientTupleDiameter Γ
                    (fun e : E => torusFirstStepModeQuotientEquiv T
                      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1))) *
                    (a⁻¹)^(m+1) * (12*δ*Real.exp (-rate*Real.sqrt ((T.scale : ℝ)*s.val))/s.val^2)) := by
  obtain ⟨p, hp, hPressure⟩ := freeDimerPressure_uniform_lowerBound W
  let η := p/32
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨capT,hCapT,stencil⟩ :=
    physicalT3_nativeUVStencilReserves_on_member W hSupport hH hlo hη
  obtain ⟨capR,Rgrid,recvRate,hCapR,hRgrid,hRecvRate,receiver⟩ :=
    physicalT3_uvShortSmooth_restartCaps_of_supportBound (W := W) hSupport hExt hρ hp
  refine ⟨min 1 (min capT capR), lt_min one_pos (lt_min hCapT hCapR), ?_⟩
  intro s b P hCap hExternal
  have hs : 0 < s.val := s.property
  have hs₁ : s.val ≤ 1 := hCap.trans (min_le_left _ _)
  have hCaps := hCap.trans (min_le_right _ _)
  obtain ⟨M,μ,hM,hμ,stencil⟩ := stencil s b P (hCaps.trans (min_le_left _ _))
  obtain ⟨hPrice,hGrid⟩ := receiver P (hCaps.trans (min_le_right _ _)) hExternal
  let price := 4*Real.exp 4
  let lineCap := 8*price*M
  let u := Real.sqrt s.val
  have hu : 0 < u := Real.sqrt_pos.2 hs
  let κMax := min recvRate (min (μ/(2*u)) (p/(128*u)))
  have hκMax : 0 < κMax := lt_min hRecvRate (lt_min (by positivity) (by positivity))
  let H₀ := max 1 F.shapeConstant
  have hH₀ : 0 < H₀ := zero_lt_one.trans_le (le_max_left _ _)
  let rate := μ/2 * Real.sqrt (1/(8*H₀))
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  obtain ⟨η',v,δ,a,_,hv,hδ,ha,ha₁,hηeq,hbranch,Lpatch,Pmatch,activityAt⟩ :=
    physicalFieldRegularShortChartCaps_of_externalInputs F hexistence hparity (fun i : W.weights => i.val)
      hp hM.le (show 0 ≤ lineCap by dsimp only [lineCap,price]; positivity) (fun i => hPressure i.val i.property)
  change η' = η at hηeq
  subst η'
  let factor := η⁻¹ + 2*(M*price)/η^2
  refine ⟨κMax,a,δ*factor,rate,hκMax,ha,ha₁,?_,hrate,?_⟩
  · dsimp only [factor,price]
    positivity
  refine activityAt.mono ?_
  intro β hActivity D hβ
  obtain ⟨N₀,hActivity⟩ := hActivity hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho κ hκ hκMax' E m e
  cases S with
  | mk V z discarded order J₀ t₀ scale₀ hscale₀ =>
    change V = P.fast i at hS
    subst V
    intro z' O cut Γ
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J₀,t₀,scale₀,hscale₀⟩
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    have hw : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hSupportEq : firstStepFamilyMovingSupportConstant S.family.source = support := P.support_eq i
    have hDisp : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d :=
      ((congrArg (· * s.val) hSupportEq).trans P.d_eq.symm).le
    obtain ⟨hSpec,hRest,hImage,hFast,_,U₀,W₀,hU₀,hW₀,hPlane⟩ :=
      stencil hShape hSize i z G ⟨hy₀,hy₁,hy₂⟩ S rfl rfl r hr
    have hWeights : cut.cutoff.weights = i.val := by rw [P.cut_eq i]; rfl
    have hslow q (hq : q ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) ∘ G.grid)) :
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid q).2⁻¹ := by
      rw [physicalTorusOuterModeCutoff_eq_one_of_retained G S O i.val P.d P.d_pos (P.angle i)
        hw hDisp hO (P.inside i) cut (P.cut_eq i) q hq]
      exact zero_lt_one
    have hRecv := hκMax'.trans (min_le_left _ _)
    have hμβ := (le_div_iff₀ (show 0 < 2*u by positivity)).mp
      (hκMax'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hκp := (le_div_iff₀ (show 0 < 128*u by positivity)).mp
      (hκMax'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hκp' : κ*u ≤ p/128 := by linarith only [hκp, show κ*(128*u)=128*(κ*u) by ring]
    have hMassExt := FirstStepFamilyData.one_le_externalMass_of_profile (P.K i) z
      (fun k => by rw [P.weight_eq i]; exact P.external_eq i z k)
    let Rgrid' := 2*Rgrid*P.C.externalMass
    have hR : 0 ≤ Rgrid' := by dsimp only [Rgrid']; positivity [P.C.externalMass_pos]
    have hR' : Rgrid ≤ Rgrid' := by
      dsimp only [Rgrid']
      nlinarith only [mul_nonneg hRgrid.le (sub_nonneg.mpr hMassExt),hRgrid]
    have hReceiving flavor := (hGrid i z flavor T G.twist (κ*u) (mul_nonneg hκ hu.le)
      (mul_le_mul_of_nonneg_right hRecv hu.le)).trans hR'
    let t := 2*Rgrid'*ρ*u
    have hReserve : t*price + 2*κ*u ≤ η := by
      calc
        t*price + 2*κ*u = (4*Rgrid*P.C.externalMass*ρ*u)*price + 2*κ*u := by
          dsimp only [t,Rgrid']
          ring
        _ ≤ η := hPrice κ hκp'
    have hStencilReserve :
        (2 * Rgrid' * ρ * Real.sqrt s.val) * (4 * Real.exp 4) +
          2 * (κ * Real.sqrt s.val) ≤ η := by
      simpa only [t, price, u, mul_assoc] using hReserve
    let f := physicalVacuumNativeLatticeRow S.family S.member O 0
    let μ' := μ/2
    have hμ' : 0 < μ' := by dsimp only [μ']; positivity
    have hSplit : κ*u + μ' ≤ μ := by dsimp only [μ']; linarith only [hμβ]
    obtain ⟨hf,hfMass⟩ := firstTreeExternalWeightedL1_mono f μ μ' (by dsimp only [μ']; linarith only [hμ]) hFast.1
    obtain ⟨hline,hlineMass⟩ := firstTreeExternalWeightedL1_mono f μ (κ*u+μ') hSplit hFast.1
    have hWeighted x : firstIntegrationSpatialWeight (κ*u) x *
        (firstIntegrationSpatialWeight μ' x * ‖f x‖) =
        firstIntegrationSpatialWeight (κ*u+μ') x * ‖f x‖ := by
      simp only [firstIntegrationSpatialWeight, add_mul, Real.exp_add, mul_assoc]
    have hLineMass : (∑' x, firstIntegrationSpatialWeight (κ*u) x *
        (firstIntegrationSpatialWeight μ' x * ‖f x‖)) ≤ M := by
      simp only [hWeighted]
      exact hlineMass.trans hFast.2
    obtain ⟨A,hRoot,hAct⟩ := hActivity ξ hξ Q hT hN i
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) G.twist hy₀ hy₁ hy₂
    let Fsrc := Real.exp (κ * Real.sqrt (s.val * quotientTupleDiameter Γ
      (fun e : E => torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1)))
    let gain := Real.exp (-μ' * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let markScale := gain*factor
    let Z := ENNReal.ofReal (markScale/s.val^2)
    let charge := a^(m+1)/Fsrc
    let B := Fsrc * (a⁻¹)^(m+1) * (12*δ*markScale/s.val^2)
    have hF : 0 < Fsrc := Real.exp_pos _
    have hB : 0 ≤ B := by dsimp only [B,markScale,gain,factor,price]; positivity
    have hBudget : 12 * ENNReal.ofReal δ * Z ≤ ENNReal.ofReal (charge*B) :=
      (physicalT3_uvShortMember_charge_budget (scale := markScale) (s := s.val) hF ha hδ.le m).le
    have hSqrt : Real.sqrt ((η/4)^2) ≤ η/4 := by
      rw [Real.sqrt_sq (by positivity : 0 ≤ η/4)]
    have hProjected := physicalFieldShort_endpoints_fiveEta_of_projectedCaps D β ξ Q hT
      G.twist i.val cut hWeights Lpatch (Pmatch i) e (M := M) (η := η) (a := a) A hAct
    have hGain : gain ≤ Real.exp (-rate*Real.sqrt ((T.scale : ℝ)*s.val)) :=
      physicalT3_uvShortMember_gain_le D hT ((F.shapeConstant_bound β hβ).trans (le_max_right _ _))
        hs.le hs₁ hμ.le
    have hBound : B ≤ Fsrc * (a⁻¹)^(m+1) *
        (12*(δ*factor)*Real.exp (-rate*Real.sqrt ((T.scale : ℝ)*s.val))/s.val^2) := by
      calc
        B = Fsrc * (a⁻¹)^(m+1) * (12*(δ*factor)*gain/s.val^2) := by dsimp only [B,markScale]; ring
        _ ≤ _ := by
          have hPrefactor : 0 ≤ Fsrc * (a⁻¹)^(m+1) :=
            mul_nonneg hF.le (pow_nonneg (inv_nonneg.mpr ha.le) _)
          have hNumerator : 0 ≤ 12 * (δ * factor) := by
            dsimp only [factor, price]
            positivity
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGain hNumerator)
              (sq_nonneg s.val)) hPrefactor
    have hShort := physicalT3_uvSmoothAlternating_shortSum_of_reservedStencil D β hβ ξ hξ hT G
      cut hy₀ hy₁ hy₂ S O r (fun x y i k => hImage i k x y) hr o ho hslow Q i.val P.d P.d_pos
      (P.angle i) hw hDisp hO (P.inside i) (P.cut_eq i) (P.sep i) Lpatch (Pmatch i)
      hη (sq_nonneg (η/4)) hSqrt U₀ W₀ hU₀ hW₀ hPlane hM.le hμ' ha ha₁
      e (κ := κ) (ρ := ρ) (s := s.val) (Rgrid := Rgrid') (v := v) (L := M) (δ := δ) (B := B) hκ hρ hs hR hv hB hδ.le A hSpec hRest hf
      (hfMass.trans hFast.2) hReceiving
      (by
        intro k owner p
        refine ⟨fun v => (hProjected k owner p v).1, ?_⟩
        intro v
        simpa only [mul_assoc] using (hProjected k owner p v).2)
      hStencilReserve (hline.congr (fun x => (hWeighted x).symm)) hLineMass hRoot hbranch hBudget
      (physicalT3_uvSmoothChartRegularPlaneOrders_degree_of_historyDegree D hT e
        (fun _ owner u => (physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT e owner u).choose_spec.choose)
        (fun _ owner u => physicalFieldRegularPlaneFastHistory_symm_degree_of_signedSlots D hT e owner u))
    unfold physicalT3_uvSmoothOriginalShortNormBound
    exact ⟨hShort.1,hShort.2.trans hBound⟩

end TiltedIsing.Impl.RG.Packet3
