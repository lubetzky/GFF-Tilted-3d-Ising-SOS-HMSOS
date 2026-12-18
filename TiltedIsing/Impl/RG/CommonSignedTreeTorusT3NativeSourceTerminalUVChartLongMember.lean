-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLongMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLongNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartMemberPrices
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPressure
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVGridDoublePrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartActivity
import Mathlib.Tactic

/-! # Long regular smooth UV rows at the common selected member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped Classical Topology ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The long regular UV rows at a selected member have a common winding
rate fixed before temperature, torus, twist and word. The restart cap
retains the doubled exterior degree price for the short comparison. -/
theorem physicalT3_uvSmoothChart_longNorm_le_of_memberCaps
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
          let I := {j : {j : PhysicalT3UVChartFibre T e // VacuumRegularInputs D j.2.2.1.val} //
            let A := physicalT3_uvSmoothChartRegularHistory D e j.val j.property
            vacuumTreeSystole T / 4 ≤ A.treeLength hT (A.shortestLift hT)}
          let src (j : E) := torusFirstStepModeQuotientEquiv T
            (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge j.val)).1.val.1
          let row := physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o e κ ρ s.val hρ s.property
          Summable (fun j : I => ‖row j.val.val‖) ∧
            (∑' j : I, ‖row j.val.val‖) ≤ Real.exp (κ * Real.sqrt (s.val * quotientTupleDiameter Γ[T] src)) *
              (a⁻¹)^(m+1) * (12 * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s.val)) / s.val^2) := by
  obtain ⟨p, hp, hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  let η := p/16
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨capP, hcapP, prices⟩ := physicalT3_uvShellZero_memberPrices_of_supportBound W hSupport hH hlo hη
  obtain ⟨capR, R, recvRate, hcapR, hR, hRecvRate, receiver⟩ :=
    physicalT3_terminalUVSmooth_gridRow_doublePriceRestart_of_supportBound (W := W) hSupport hExt hρ hp
  refine ⟨min 1 (min capP capR), lt_min zero_lt_one (lt_min hcapP hcapR), ?_⟩
  intro s b P hCap hmassCap
  have hs₁ : s.val ≤ 1 := hCap.trans (min_le_left _ _)
  have hCap' := hCap.trans (min_le_right _ _)
  obtain ⟨M, L, fastRate, hM, hL, hFastRate, prices⟩ := prices P (hCap'.trans (min_le_left _ _))
  obtain ⟨hDegree, hGrid⟩ := receiver P (hCap'.trans (min_le_right _ _)) hmassCap
  let u := Real.sqrt s.val
  let Lfast := 32 * Real.exp 4 * L
  let K := 4 * Real.exp 4
  have hu : 0 < u := Real.sqrt_pos.2 s.property
  let κMax := min (min recvRate (fastRate/(2*u))) (min (P.C.externalExponent/u) (p/(64*u)))
  let c := min (fastRate/(2*u)) (p/32)
  let H₀ := max 1 F.shapeConstant
  let rate := c * Real.sqrt (1 / (24 * H₀))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hκMax : 0 < κMax := lt_min (lt_min hRecvRate (by positivity))
    (lt_min (div_pos P.C.externalExponent_pos hu) (by positivity))
  obtain ⟨a, δ, ha, ha₁, hδ, hbranch, activity⟩ :=
    physicalT3_uvSourcedChartPressure_of_externalInputs F hexistence hparity hp hη le_rfl hM.le
      (show 0 ≤ Lfast by dsimp [Lfast]; positivity)
  have hPositive : 0 < H₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨κMax, a, δ, rate, hκMax, ha, ha₁, hδ, by dsimp only [rate]; positivity, ?_⟩
  filter_upwards [activity] with β activity
  intro D hβ
  obtain ⟨N₀,activity⟩ := activity hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho κ hκ hκMax' E m e
  have hPrice := prices hShape hSize G i S hS r hr hy₀ hy₁ hy₂
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let O := P.O i z
    let cut := P.cut i
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    have hExterior : κ * u ≤ P.C.externalExponent :=
      (le_div_iff₀ hu).mp (hκMax'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hFastκ := (le_div_iff₀ (show 0 < 2*u by positivity)).mp
      (hκMax'.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hFastc := (le_div_iff₀ (show 0 < 2*u by positivity)).mp
      (show c ≤ fastRate/(2*u) from min_le_left _ _)
    have hFast : (κ+c) * u ≤ fastRate := by linarith
    have hRecv : κ ≤ recvRate := hκMax'.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hSpatial : κ * u ≤ p/64 := by
      have h := (le_div_iff₀ (show 0 < 64*u by positivity)).mp
        (hκMax'.trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have hcP : c ≤ p/32 := min_le_right _ _
    obtain ⟨hf, hmass⟩ := physicalT3_uvShellZero_memberExterior_le P i z hExterior
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let t := 2 * R * firstStepPlanarWeightedNorm (κ*u) f * ρ * u
    have ht : t ≤ 2 * R * P.C.externalMass * ρ * u := by
      dsimp only [t]
      gcongr
    let κ' := κ + c / (2*u)
    have hShift : 4 * κ' * u = 4 * κ * u + 2*c := by
      dsimp only [κ']
      field_simp [hu.ne']
      ring
    have htK := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*K by positivity)
    have hDegree' : (2 * R * P.C.externalMass * ρ * u) * (2*K) ≤ p/16 := by
      change 32 * (2 * R) * P.C.externalMass * ρ * u * K ≤ p at hDegree
      linarith [show 32 * (2 * R) * P.C.externalMass * ρ * u * K =
        16 * ((2 * R * P.C.externalMass * ρ * u) * (2*K)) by ring]
    have hReserve : 4 * κ' * u + 2 * (t*K) ≤ p/4 := by
      rw [hShift]
      linarith
    have hW : cut.cutoff.weights = i.val := by rw [P.cut_eq i]; rfl
    have hw := hpressure i.val i.property
    rw [← hW] at hw
    obtain ⟨chart₀,hActivity⟩ := activity ξ hξ Q hT hN cut.cutoff.weights hw
    let chart := uvSourcedPatchChart (J := J[T,E]) chart₀
    obtain ⟨hdet,hActivity⟩ := hActivity G.twist hy₀ hy₁ hy₂ J[T,E]
    let B := 12 * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s.val)) / s.val^2
    have hB : 0 ≤ B := by unfold B; positivity
    refine physicalT3_uvSmoothChart_longNorm_le_of_chargedMass D β ξ hT G S O cut r o e hκ hρ s.property ha hB ?_
    have hmassBound := physicalT3_uvSmoothChart_longMass_le_of_patchPrices Q hT G S O hO cut r hr o ho
      e chart hη ha ha₁ hκ hρ.le s.property hs₁ hR.le hη hc.le ((F.shapeConstant_bound β hβ).trans (le_max_right 1 F.shapeConstant)) _ _
      hdet hf (fun w => hGrid i z w T G.twist (κ*u) (mul_nonneg hκ hu.le)
        (mul_le_mul_of_nonneg_right hRecv hu.le))
      (fun j => hPrice.1 (j.2.2.2.assign (n := 1) (fun _ => 0)) chart)
      (hPrice.2 ((κ+c)*u) (mul_nonneg (add_nonneg hκ hc.le) hu.le) hFast)
      (fun x => ?_) hbranch
    · refine hmassBound.trans_eq ?_
      rw [show -c * (Real.sqrt (1 / (24 * H₀)) * Real.sqrt ((T.scale : ℝ) * s.val)) =
          -rate * Real.sqrt ((T.scale : ℝ) * s.val) by dsimp only [rate]; ring,
        ENNReal.ofReal_div_of_pos (pow_pos s.property 2),
        ENNReal.ofReal_mul (show 0 ≤ 12*δ by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12)]
      simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_assoc]
    · refine (le_of_eq ?_).trans (hActivity t κ' s.val hReserve x)
      apply tsum_congr
      intro q
      by_cases hx : x ∈ torusFirstTreesInputSupport q
      · simp only [ite_eq_left hx]
        have hSize : ((torusFirstTreesInputSupport q).card : ℝ) = 2 * vacuumTorusInputSize q := by
          rw [← torusFirstTrees_inputPattern_support, rgTorusPatternSupport_card, Nat.cast_mul]
          cases q <;> simp [torusFirstTreesInputPattern, vacuumTorusInputSize]
        have hExponent : 2 * κ * Real.sqrt s.val * (torusFirstTreesInputSupport q).card +
            2 * c * vacuumTorusInputSize q = 2 * κ' * Real.sqrt s.val * (torusFirstTreesInputSupport q).card := by
          rw [hSize]
          linear_combination (-(vacuumTorusInputSize q)) * hShift
        rw [hExponent]
      · simp only [ite_eq_right hx]

end TiltedIsing.Impl.RG.Packet3
