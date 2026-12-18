-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMarkov
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSlottedAlternation
import Mathlib.Tactic

/-! # The long native chart mass summed over connected orders

This assembly keeps the connected-order fibre in the index while selecting a largest pin and
applying the extended-length Markov estimate. The root profile is used once on the dependent sum of
all order fibres, so the exported budget is independent of the connected order. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- **The chart mass of the long native comparison, summed over every connected order.** The
connected-order fibres remain disjoint through the pin estimate and are then joined by the one
all-degree root profile. In particular, this is one budget for any finite set of connected-order
and receiving-coordinate pairs. The weighted receiving-column bound `hBw` is kept as a named input. -/
theorem uvSlottedLong_chartMass_allOrders_tsum_le_of_rootProfile
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (V : Finset (UVNativeFieldEndpoint T))
    (lenF : ∀ k n, Fin (n + 2) → UVNativeFieldHistory T k → Option ℝ) (Rlong c₀ : ℝ)
    (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ) (he : ∀ x, 0 ≤ e x) (hc₀ : 0 ≤ c₀)
    (hdom : ∀ k n i (h : UVNativeFieldHistory T k) (L : ℝ), lenF k n i h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (hlen : ∀ k n i (j : UVSmallTupleCarrier F T k),
      (lenF k n i (uvSmallTupleToField j)).any (fun L => decide (Rlong ≤ L)) = true ↔
        Rlong ≤ j.2.val.regularLength F hT j.1 +
          (e (j.2.val.emitter (uvSlotOfDegree n i j)).2 + c₀))
    {κc sc Hs : ℝ} (ρ : ℝ) (hρ : 0 < ρ) (hκc : 0 ≤ κc) (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hHs : 0 < Hs) (hShape : rgTorusShapeNorm T ≤ Hs) {Ā : ℝ} (hĀ : 0 < Ā)
    (hA : uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Ā)
    (w : LiquidHoneycombWeights) (hw : cut.cutoff.weights = w)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (chart : ∀ p : TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M sMax a v rate Lfast : ℝ}
    (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    (hsMax : sc ≤ sMax) (ha : 0 ≤ a) (hv : 0 < v)
    (hreserve : η + 2*((ρ * Real.sqrt sc * Ā)*(4 * Real.exp 4)) + 2*v ≤ rate)
    (δ₀ Bw : ℝ≥0∞)
    (hBw : ∑' x, uvWeightedLeg G S O ix cut r a sc c₀ e x ≤ Bw)
    (hκa : κc * Real.sqrt (48 * Hs ^ 2) ≤ a / 2) (hRlong : (T.scale : ℝ) / (24 * Hs) ≤ Rlong) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites 1
    let symbol := uvTaggedNativeFastSample G S O 1
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    let δ := ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η))) * δ₀
    let L := ENNReal.ofReal (32 * Real.exp 4 * Lfast)
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card X[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) * symbol χ - 1‖) ≤ A₀ →
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    (let f (q : HexCoord ⧸ Γ[T]) := (Fintype.card X[T] : ℂ)⁻¹ *
        ∑ χ : χs, symbol χ * χ (-q)
     firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt sc) f ≤ Lfast) →
    (∀ x, (∑' p : TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)],
      if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
        ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) *
          ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
      else 0) ≤ δ₀) →
    (∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal
        (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → Q[T],
          finiteVolumeJetChartWeight Γ[T] κc ρ sc ⟨n, α, q⟩ *
            ‖(∑ σ : Equiv.Perm (Fin (n + 2)), (σ.sign : ℂ) *
                uvLongWindowGen F β ξ hT G S O ix cut r k V (lenF k n (σ.symm 0)) Rlong (n + 2)
                  (fun j => (((fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i)) ∘ σ) j).1)
                  (fun j => (((fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i)) ∘ σ) j).2)) /
              ∏ j : Fin (n + 1), finiteVolumeBBFLegGauge Γ[T]
                (G.flavorTwist (physicalNativeShellChart (movingNativeChart O))) (α j.succ).1 (q j)‖)) ≤
      ENNReal.ofReal (sc⁻¹ ^ 2 * Ā⁻¹ * Real.exp (-((a / 2) * Real.sqrt (sc * Rlong)))) *
        ((δ / (1 - 4 * (L * δ / ENNReal.ofReal v))) * Bw) := by
  intro C symbol χs δ L hspec hstencil hdet hfast hsite
  let expChart := Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))
  let invBudget := sc⁻¹ ^ 2 * Ā⁻¹
  let massBudget := δ / (1 - 4 * (L * δ / ENNReal.ofReal v))
  let allRows := Σ k : ℕ, UVSmallTupleCarrier F T k
  have hchoose : ∀ k : ℕ, ∃ istar : ∀ n : ℕ, Fin (n + 2),
      (∀ n i, uvLongPinMassGen F β ξ hT G S O ix cut r k V (lenF k) Rlong κc sc n i ≤
        uvLongPinMassGen F β ξ hT G S O ix cut r k V (lenF k) Rlong κc sc n (istar n)) ∧
      ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) *
          uvLongPinMassGen F β ξ hT G S O ix cut r k V (lenF k) Rlong κc sc n (istar n)) ≤
        ENNReal.ofReal (expChart * invBudget) *
          ∑' j : UVSmallTupleCarrier F T k,
            uvLongBodyGen F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong
              (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀) istar j := by
    intro k
    exact uvLongWindowGen_pinMass_tsum_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr k V
      (lenF k) Rlong (fun j sl => e (j.2.val.emitter sl).2 + c₀) (hdom k) (hlen k)
      ρ hρ hκc hsc hsc1 hShape hĀ hA
  choose istar hmax hsum using hchoose
  let t : ℝ := ρ * Real.sqrt sc * Ā
  have ht0 : 0 ≤ t := by positivity
  let leg := uvWeightedLeg G S O ix cut r a sc c₀ e
  have hcov := (uvTaggedImageData_one G S O cut r G.sites).1
  have hprofile := uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees_leg
    (D := F) Q hT G cut S O w hw r hr hsep 1 hslow (∅ : Finset CoefficientRgEdge) chart hy₀ hy₁ hy₂
    hη hA₀ hA₀η hM hsc.le ht0 hsMax ha hv hreserve leg δ₀ hspec hstencil hdet hfast hsite
    (fun j => uvDegreeSlot (fun n => istar j.1 n) j.2.2.val.degree j.2.2.property)
  have hprofile' := hprofile
  rw [hcov] at hprofile'
  have hpinSum :
      (∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) *
        sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) *
        uvLongPinMassGen F β ξ hT G S O ix cut r k V (lenF k) Rlong κc sc n (istar k n))) ≤
        ENNReal.ofReal (expChart * invBudget) *
          ∑' j : allRows, uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
            (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀) (fun n => istar j.1 n) j.2 := by
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (expChart * invBudget) *
            ∑' j : UVSmallTupleCarrier F T k,
              uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
                (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀) (istar k) j :=
          ENNReal.tsum_le_tsum fun k => hsum k
      _ = ENNReal.ofReal (expChart * invBudget) *
            ∑' j : allRows, uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
              (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀) (fun n => istar j.1 n) j.2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
  have hmarkov := uv_extLength_markov_step
    (ι := allRows)
    (fun j => (ENNReal.ofReal (t ^ j.2.2.val.degree) *
        ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
          (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
        ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
          (j.2.2.val.emitter (uvDegreeSlot (fun n => istar j.1 n)
            j.2.2.val.degree j.2.2.property)).2))
    (fun j => j.2.2.val.regularLength F hT j.2.1)
    (fun j => e (j.2.2.val.emitter (uvDegreeSlot (fun n => istar j.1 n)
      j.2.2.val.degree j.2.2.property)).2 + c₀)
    (a := a) (s := sc) Rlong ha hsc.le
    (fun j => uvNativeTuple_regularLength_nonneg F hT j.2.1 j.2.2.val)
    (fun j => add_nonneg (he _) hc₀)
  have hprofileWeighted :
      (∑' j : allRows,
        ((ENNReal.ofReal (t ^ j.2.2.val.degree) *
          ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
            (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
          ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.2.val.emitter (uvDegreeSlot (fun n => istar j.1 n)
              j.2.2.val.degree j.2.2.property)).2)) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * j.2.2.val.regularLength F hT j.2.1))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (e (j.2.2.val.emitter (uvDegreeSlot (fun n => istar j.1 n)
              j.2.2.val.degree j.2.2.property)).2 + c₀))))) ≤ massBudget * Bw := by
    refine le_trans ?_ (hprofile'.trans (mul_le_mul' le_rfl hBw))
    refine ENNReal.tsum_le_tsum fun j => ?_
    dsimp only [leg, uvWeightedLeg]
    exact le_of_eq (by ac_rfl)
  have hbody :
      (∑' j : allRows, uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
        (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀)
        (fun n => istar j.1 n) j.2) =
      ∑' j : allRows, if Rlong ≤ j.2.2.val.regularLength F hT j.2.1 +
          (e (j.2.2.val.emitter (uvDegreeSlot (fun n => istar j.1 n)
            j.2.2.val.degree j.2.2.property)).2 + c₀) then
        (ENNReal.ofReal (t ^ j.2.2.val.degree) *
          ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
            (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
          ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.2.val.emitter (uvDegreeSlot (fun n => istar j.1 n)
              j.2.2.val.degree j.2.2.property)).2)
      else 0 := by
    change (∑' j : Σ k : ℕ, UVSmallTupleCarrier F T k,
      uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
        (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀)
        (fun n => istar j.1 n) j.2) = _
    apply tsum_congr
    intro j
    rcases j with ⟨k, q, h⟩
    unfold uvLongBodyGen
    dsimp [uvSmallTupleToField, UVNativeTupleHistory.assign]
  have hbodyBound :
      (∑' j : allRows, uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
        (fun j => fun sl => e (j.2.val.emitter sl).2 + c₀)
        (fun n => istar j.1 n) j.2) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt (sc * Rlong)))) * (massBudget * Bw) := by
    rw [hbody]
    exact hmarkov.trans (mul_le_mul' le_rfl hprofileWeighted)
  have hpinBound := hpinSum.trans (mul_le_mul' le_rfl hbodyBound)
  have habs := uvChartExponent_absorb_torus hHs hκc hsc.le (D := 2 * Hs * (T.scale : ℝ))
    (N := (T.scale : ℝ)) le_rfl hRlong hκa
  have hconst : 0 ≤ invBudget := by positivity
  have hfinal : ENNReal.ofReal (expChart * invBudget) *
      (ENNReal.ofReal (Real.exp (-(a * Real.sqrt (sc * Rlong)))) * (massBudget * Bw)) ≤
      ENNReal.ofReal (invBudget * Real.exp (-((a / 2) * Real.sqrt (sc * Rlong)))) *
        (massBudget * Bw) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hconst)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) * invBudget *
          Real.exp (-(a * Real.sqrt (sc * Rlong))) =
        invBudget * (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
          Real.exp (-(a * Real.sqrt (sc * Rlong)))) := by ring
      _ ≤ invBudget * Real.exp (-((a / 2) * Real.sqrt (sc * Rlong))) :=
        mul_le_mul_of_nonneg_left habs hconst
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun n => ?_).trans
    (hpinBound.trans hfinal)
  refine ENNReal.ofReal_le_ofReal ?_
  exact uvSlottedAlt_chartMass_le G (physicalNativeShellChart (movingNativeChart O))
    (uvFlavorTwist_norm_eq_one G _) κc ρ sc hρ hsc n
    (fun i z => uvLongWindowGen F β ξ hT G S O ix cut r k V (lenF k n i) Rlong (n + 2)
      (fun j => (z j).1) (fun j => (z j).2)) (hmax k n)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
