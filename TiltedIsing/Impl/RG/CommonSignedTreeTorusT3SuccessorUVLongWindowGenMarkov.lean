-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeLongMassLeg
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleRootProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartAbsorb
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLegNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVChartExponent
import Mathlib.Tactic

/-! # The long window at an extended length against the root profile of the tuple lemma

The cut of the long window is at the length `regularLength j + (e x + c₀)`, `x` the emitting vertex
of the pinned slot, `e` a nonnegative function of the vertex (in the application, its displacement
from the pinned root) and `c₀ ≥ 0` a margin. The Markov step on the exponential reserve gives the
decay `exp(-a sqrt(s R))`; the weight `exp(a sqrt(s (e x + c₀)))` of the extra term is put on the
leg, and the root profile of the tuple lemma
(`uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees_leg`) at that leg bounds
the sum over the carrier of all orders by its cap times the sum of the weighted leg. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The leg of the pinned slot weighted by the extra term of the length. -/
@[expose] noncomputable def uvWeightedLeg
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (a sc c₀ : ℝ) (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
    ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * (e x + c₀))))

/-- The sum over the carrier of order `k + 1` of the collected weights at the extended length is at
most the sum over the carrier of all orders, at the tagged covariance of compensator value `1`. -/
theorem uvLongBodyGen_tsum_le_markovSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (t Rlong c₀ : ℝ) (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ)
    (istar : ∀ n : ℕ, Fin (n + 2)) :
    ∑' j : UVSmallTupleCarrier F T k,
        uvLongBodyGen F β ξ hT G S O ix cut r t Rlong
          (fun j sl => e (j.2.val.emitter sl).2 + c₀) istar j ≤
      ∑' j : (Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern F T,
          {h : UVNativeTupleHistory (fun i => (.inl (q i).val :
            TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)])) // 0 < h.degree}),
        if Rlong ≤ j.2.2.val.regularLength F hT j.2.1 +
            (e (j.2.2.val.emitter (uvDegreeSlot istar j.2.2.val.degree j.2.2.property)).2 + c₀) then
          ((ENNReal.ofReal (t ^ j.2.2.val.degree) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
              (uvTaggedSiteCovariance G S O cut r G.sites 1)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
            ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
              (j.2.2.val.emitter (uvDegreeSlot istar j.2.2.val.degree j.2.2.property)).2))
        else 0 := by
  have hcov := (uvTaggedImageData_one G S O cut r G.sites).1
  let ι : UVSmallTupleCarrier F T k → (Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern F T,
      {h : UVNativeTupleHistory (fun i => (.inl (q i).val :
        TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)])) // 0 < h.degree}) :=
    fun j => ⟨k, j⟩
  have hι : Function.Injective ι := fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  refine le_trans (le_of_eq (tsum_congr fun j => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective hι
    (fun j : (Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern F T,
        {h : UVNativeTupleHistory (fun i => (.inl (q i).val :
          TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)])) // 0 < h.degree}) =>
      if Rlong ≤ j.2.2.val.regularLength F hT j.2.1 +
          (e (j.2.2.val.emitter (uvDegreeSlot istar j.2.2.val.degree j.2.2.property)).2 + c₀) then
        ((ENNReal.ofReal (t ^ j.2.2.val.degree) *
          ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
            (uvTaggedSiteCovariance G S O cut r G.sites 1)
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
          ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.2.val.emitter (uvDegreeSlot istar j.2.2.val.degree j.2.2.property)).2))
      else 0))
  unfold uvLongBodyGen
  rw [hcov]
  rfl

/-- The Markov step on the exponential reserve at an extended length: the part of a nonnegative
series where `L j + x j` is at least `R` is at most `exp(-a sqrt(s R))` times the series weighted by
`exp(a sqrt(s L j))` and `exp(a sqrt(s x j))`. -/
theorem uv_extLength_markov_step {ι : Type*} (w : ι → ℝ≥0∞) (L x : ι → ℝ) {a s : ℝ} (R : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hL : ∀ j, 0 ≤ L j) (hx : ∀ j, 0 ≤ x j) :
    ∑' j, (if R ≤ L j + x j then w j else 0) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt (s * R)))) *
        ∑' j, (w j * ENNReal.ofReal (Real.exp (a * Real.sqrt (s * L j)))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt (s * x j))) := by
  refine (uvTuple_long_tsum_le_of_exp_weight w (fun j => L j + x j) R ha hs).trans
    (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun j => ?_))
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h := uvSqrt_add_le (mul_nonneg hs (hL j)) (mul_nonneg hs (hx j))
  rw [← mul_add]
  rw [show s * (L j + x j) = s * L j + s * x j by ring]
  exact mul_le_mul_of_nonneg_left h ha

/-- **The summed scale-weighted pinned masses of the long window at an extended length, from the
root profile of the tuple lemma.** The long window is cut at the length
`regularLength + (e x + c₀)`, `x` the emitting vertex of the pinned slot. The premises of the root
profile (`hspec`, `hstencil`, `hdet`, `hfast` at the rate `a sqrt s`, `hsite`, `hreserve` at
`t = ρ sqrt(s) Ā`) are the consumer's; the sum of the weighted leg is bounded by `Bw`. The
conclusion bounds `∑' n, ρ^(n+2) s^((n+2)/2-2)` times the largest pinned mass at degree `n + 2` by
`s^{-2} Ā^{-1} exp(-(a/2) sqrt(s R))` times the cap of the tuple lemma times `Bw`, provided
`κ sqrt(48 H²) ≤ a / 2` and `N / (24 H) ≤ R`. -/
theorem uvLongWindowGen_pinMass_le_of_rootProfile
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
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T))
    (lenF : ∀ n : ℕ, Fin (n + 2) → UVNativeFieldHistory T k → Option ℝ) (Rlong c₀ : ℝ)
    (e : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ) (he : ∀ x, 0 ≤ e x) (hc₀ : 0 ≤ c₀)
    (hdom : ∀ n i (h : UVNativeFieldHistory T k) (L : ℝ), lenF n i h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (hlen : ∀ n i (j : UVSmallTupleCarrier F T k),
      (lenF n i (uvSmallTupleToField j)).any (fun L => decide (Rlong ≤ L)) = true ↔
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
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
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
    ∃ istar : ∀ n : ℕ, Fin (n + 2),
      (∀ n i, uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n i ≤
        uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n (istar n)) ∧
      ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) *
          uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n (istar n)) ≤
        ENNReal.ofReal (sc⁻¹ ^ 2 * Ā⁻¹ *
            Real.exp (-((a / 2) * Real.sqrt (sc * Rlong)))) *
          ((δ / (1 - 4 * (L * δ / ENNReal.ofReal v))) * Bw) := by
  intro C symbol χs δ L hspec hstencil hdet hfast hsite
  obtain ⟨istar, hmax, hsum⟩ := uvLongWindowGen_pinMass_tsum_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq
    ix cut hr k V lenF Rlong (fun j sl => e (j.2.val.emitter sl).2 + c₀) hdom hlen ρ hρ hκc hsc hsc1
    hShape hĀ hA
  refine ⟨istar, hmax, hsum.trans ?_⟩
  set t : ℝ := ρ * Real.sqrt sc * Ā with ht
  have ht0 : 0 ≤ t := by positivity
  -- the profile of the tuple lemma at the weighted leg
  have hprof := uvTaggedNative_rootProfile_le_of_quotientMass_and_incidentCap_allDegrees_leg
    (D := F) Q hT G cut S O w hw r hr hsep 1 hslow (∅ : Finset CoefficientRgEdge) chart hy₀ hy₁ hy₂
    hη hA₀ hA₀η hM hsc.le ht0 hsMax ha hv hreserve
    (uvWeightedLeg G S O ix cut r a sc c₀ e) δ₀ hspec hstencil hdet hfast hsite
    (fun j => uvDegreeSlot istar j.2.2.val.degree j.2.2.property)
  have h1 := uvLongBodyGen_tsum_le_markovSum F β ξ hT G S O ix cut r (k := k) t Rlong c₀ e istar
  refine (mul_le_mul' le_rfl h1).trans ?_
  -- the Markov step
  have h2 := uv_extLength_markov_step
    (ι := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern F T,
          {h : UVNativeTupleHistory (fun i => (.inl (q i).val :
            TorusFirstTreesInput T J[T,(∅ : Finset CoefficientRgEdge)])) // 0 < h.degree})
    (fun j => (ENNReal.ofReal (t ^ j.2.2.val.degree) *
            ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
              (uvTaggedSiteCovariance G S O cut r G.sites 1)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
              (j.2.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
            ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
              (j.2.2.val.emitter (uvDegreeSlot istar j.2.2.val.degree j.2.2.property)).2))
    (fun j => j.2.2.val.regularLength F hT j.2.1)
    (fun j => e (j.2.2.val.emitter (uvDegreeSlot istar j.2.2.val.degree j.2.2.property)).2 + c₀)
    (a := a) (s := sc) Rlong ha hsc.le
    (fun j => uvNativeTuple_regularLength_nonneg F hT j.2.1 j.2.2.val)
    (fun j => add_nonneg (he _) hc₀)
  refine (mul_le_mul' le_rfl h2).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (?hmid : _ ≤ (δ / (1 - 4 * (L * δ / ENNReal.ofReal v))) * Bw))).trans ?final
  case hmid =>
    refine le_trans (le_of_eq ?_) (hprof.trans (mul_le_mul' le_rfl hBw))
    refine tsum_congr fun j => ?_
    unfold uvWeightedLeg
    ring
  case final =>
    -- absorb the chart exponential
    have habs := uvChartExponent_absorb_torus hHs hκc hsc.le (D := 2 * Hs * (T.scale : ℝ))
      (N := (T.scale : ℝ)) le_rfl hRlong hκa
    have hc : 0 ≤ sc⁻¹ ^ 2 * Ā⁻¹ := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hc)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) * (sc⁻¹ ^ 2 * Ā⁻¹) *
          Real.exp (-(a * Real.sqrt (sc * Rlong))) =
        sc⁻¹ ^ 2 * Ā⁻¹ * (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
          Real.exp (-(a * Real.sqrt (sc * Rlong)))) := by ring
      _ ≤ sc⁻¹ ^ 2 * Ā⁻¹ * Real.exp (-((a / 2) * Real.sqrt (sc * Rlong))) :=
          mul_le_mul_of_nonneg_left habs hc

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
