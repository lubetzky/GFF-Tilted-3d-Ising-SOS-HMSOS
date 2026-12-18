-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSmoothSeriesSize
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartMemberPrices
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPressure
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVGridUniform
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartActivity
import Mathlib.Tactic

/-! # The full weighted shell-zero source sum at a selected member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped Classical Topology ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The actual shell-zero weighted BBF sum at a prescribed restart
degree with an endpoint-size reserve of one sixteenth of the compact pressure floor.
The exterior mass ceiling is fixed before selecting the 
member, and the scale cap pays the receiving degree charge. -/
theorem physicalT3_uvSourcedSmoothChartSeries_sizeMass_le_of_restartWeight
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo extBound ρ : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ σ > 0, ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax a δ : ℝ, 0 < κMax ∧ 0 < a ∧ a ≤ 1 ∧ 0 < δ ∧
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
          let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
          let src j := torusFirstStepModeQuotientEquiv T
            (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
          let U (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) :=
            {q : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident e owner q}
          let mass {k owner} (q : U k owner) (h : UVNativeTupleHistory q.val) :=
            let A := h.assign (n := 1) (fun _ => 0)
            let b := ((a^(m+1) : ℝ) : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C e A owner
            let label := physicalT3OuterEmittingLabel A
            let recv (j : Fin h.degree) := physicalT3AssignedSiteReadout G
              (physicalT3UVSmoothOutgoingVector G S O cut r o (label j))
            ∑ w : Fin h.degree → Fin 2, ∑ x : Fin h.degree → HexCoord ⧸ Γ[T],
              (ρ * Real.sqrt s.val)^h.degree / s.val^2 *
                (Real.exp (κ * Real.sqrt (s.val * quotientTupleDiameter Γ[T] (Sum.elim src x))) *
                  ‖b * ∏ j, recv j (if (label j).2 = 0 then jetWhiteLabel (w j) else jetBlackLabel (w j)) (x j)‖)
          (∑' k : ℕ, ∑ owner : Fin (m+1) → Fin (k+1),
            ∑' j : Σ q : U k owner, UVNativeTupleHistory q.val, ENNReal.ofReal (Real.exp (σ * ∑ i, vacuumTorusInputSize (j.1.val i)) * mass j.1 j.2)) ≤
              12 * ENNReal.ofReal δ / ENNReal.ofReal (s.val^2) := by
  obtain ⟨p, hp, hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  let η := p/16
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨capP, hcapP, prices⟩ := physicalT3_uvShellZero_memberPrices_of_supportBound W hSupport hH hlo hη
  obtain ⟨capR, R, recvRate, hcapR, hR, hRecvRate, receiver⟩ :=
    physicalT3_terminalUVSmooth_gridRow_restart_of_supportBound (W := W) hSupport hExt hρ hp
  let σ := p/16
  refine ⟨σ, by dsimp [σ]; positivity, min capP capR, lt_min hcapP hcapR, ?_⟩
  intro s b P hCap hmassCap
  obtain ⟨M, L, fastRate, hM, hL, hFastRate, prices⟩ := prices P (hCap.trans (min_le_left _ _))
  obtain ⟨hDegree, hGrid⟩ := receiver P (hCap.trans (min_le_right _ _)) hmassCap
  have hρ₀ := hρ.le
  let u := Real.sqrt s.val
  let Lfast := 32 * Real.exp 4 * L
  let K := 4 * Real.exp 4
  let κMax := min (min recvRate (fastRate/u)) (min (P.C.externalExponent/u) (p/(64*u)))
  have hu : 0 < u := Real.sqrt_pos.2 s.property
  have hK : 0 < K := by dsimp [K]; positivity
  have hκMax : 0 < κMax := lt_min (lt_min hRecvRate (by positivity))
    (lt_min (div_pos P.C.externalExponent_pos hu) (by positivity))
  obtain ⟨a, δ, ha, ha₁, hδ, hbranch, activity⟩ :=
    physicalT3_uvSourcedChartPressure_of_externalInputs F hexistence hparity hp hη le_rfl hM.le
      (show 0 ≤ Lfast by dsimp [Lfast]; positivity)
  refine ⟨κMax, a, δ, hκMax, ha, ha₁, hδ, ?_⟩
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
    have hFast : κ * u ≤ fastRate :=
      (le_div_iff₀ hu).mp (hκMax'.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hRecv : κ ≤ recvRate := hκMax'.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hSpatial : κ * u ≤ p/64 := by
      have h := (le_div_iff₀ (by positivity : 0 < 64*u)).mp
        (hκMax'.trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have hDegree' : ρ * (32*R*P.C.externalMass*u*K) ≤ p := by
      convert hDegree using 1
      dsimp only [u, K]
      ring
    obtain ⟨hf, hmass⟩ := physicalT3_uvShellZero_memberExterior_le P i z hExterior
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let t := 2 * R * firstStepPlanarWeightedNorm (κ*u) f * ρ * u
    have ht : t ≤ 2 * R * P.C.externalMass * ρ * u := by
      dsimp only [t]
      gcongr
    let κ' := κ + σ / (4*u)
    have hShift : 4 * κ' * u = 4 * κ * u + σ := by
      dsimp only [κ']
      field_simp [hu.ne']
    have hσ : 4 * κ' * Real.sqrt s.val + 2 * (t*K) ≤ p/4 := by
      change 4 * κ' * u + 2 * (t*K) ≤ p/4
      rw [hShift]
      have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*K by positivity)
      dsimp only [σ] at *
      linarith [hDegree']
    have hW : cut.cutoff.weights = i.val := by rw [P.cut_eq i]; rfl
    have hw := hpressure i.val i.property
    rw [← hW] at hw
    obtain ⟨chart₀,hActivity⟩ := activity ξ hξ Q hT hN cut.cutoff.weights hw
    let chart := uvSourcedPatchChart (J := J[T,E]) chart₀
    obtain ⟨hdet,hActivity⟩ := hActivity G.twist hy₀ hy₁ hy₂ J[T,E]
    refine physicalT3_uvSourcedSmoothChartSeries_sizeMass_le_of_patchPrices Q hT G S O hO cut r hr o ho
      e chart (σ := σ) hη ha ha₁ hκ hρ₀ s.property hR.le hη hdet _ _ hf
      (fun w => hGrid i z w T G.twist (κ*u) (mul_nonneg hκ hu.le)
        (mul_le_mul_of_nonneg_right hRecv hu.le))
      (fun _ _ _ h => hPrice.1 (h.assign (n := 1) (fun _ => 0)) chart)
      (hPrice.2 (κ*u) (mul_nonneg hκ hu.le) hFast)
      (fun x => ?_) hbranch
    refine (le_of_eq ?_).trans (hActivity t κ' s.val hσ x)
    apply tsum_congr
    intro q
    by_cases hx : x ∈ torusFirstTreesInputSupport q
    · simp only [ite_eq_left hx]
      have hSize : ((torusFirstTreesInputSupport q).card : ℝ) =
          2 * vacuumTorusInputSize q := by
        rw [← torusFirstTrees_inputPattern_support, rgTorusPatternSupport_card, Nat.cast_mul]
        cases q <;> simp [torusFirstTreesInputPattern, vacuumTorusInputSize]
      have hExponent : 2 * κ * u * (torusFirstTreesInputSupport q).card +
          σ * vacuumTorusInputSize q =
          2 * κ' * u * (torusFirstTreesInputSupport q).card := by
        rw [hSize]
        linear_combination (-(vacuumTorusInputSize q)) * hShift
      rw [show 2 * κ * Real.sqrt s.val * (torusFirstTreesInputSupport q).card +
          σ * vacuumTorusInputSize q = 2 * κ' * Real.sqrt s.val * (torusFirstTreesInputSupport q).card from hExponent]
    · simp only [ite_eq_right hx]

end TiltedIsing.Impl.RG.Packet3
