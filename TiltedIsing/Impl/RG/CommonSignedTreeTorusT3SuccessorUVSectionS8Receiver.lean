-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8P3
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldDerivativeSignedLimitsOnMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
import Mathlib.Tactic

/-! # Signed limits and section exhaustion on the same receiving frame -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal FirstSourceGaussianBanach Topology

local instance s8ReceiverOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}

/-- At a canonical frame, the correction-shell bounds supply the signed limits and
section exhaustion at the radius of each signed witness. -/
theorem S8SelectorPoint.receivingSigned_and_exhaustion_of_bounds
    [JetSamplingKernel] {S : S8Selection F W} {N : ℕ} {β : ℝ}
    (p : S8SelectorPoint S N β) (hw : p.Marked)
    (hm : p.m = Fintype.card (JetLeg × (Pt ⧸ Γ[p.T])))
    (hix : hm ▸ p.ix = (Fintype.equivFin _).symm)
    (pressure : ℝ) (hpressure : 0 < pressure)
    (hCap : S.s.val ≤ Classical.choose (physicalT3_uvFieldWindow_derivativeSignedLimits_on_member
      S.ε S.support.val pressure S.H.val S.support.property hpressure S.H.property))
    (hSize : 2 * S.H.val < (p.T.scale : ℝ))
    {η d Ci Cg Cp : ℝ} (hs : S.s.val ≤ 1) (hη : 0 < η)
    (hSpace : 2 * S.κ.val * Real.sqrt S.s.val + η ≤ S.A.val)
    (hρε : S.ρ ≤ S.ε.val⁻¹) (hd : 0 ≤ d)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm p.cert S.P.packingSize (S.P.packing p.i)
            (S.P.K p.i) p.y (fun _ => 1) S.markDegree.val (firstTreeWindowSite p.sites n) t)
          (firstTreeWindowOutput p.sites n) S.A.val root) ≤ ENNReal.ofReal d) :
    let O := S.P.O p.i p.y
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    JetKernelTreeShellControl g S.κ.val r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight S.κ.val r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    1 / Real.sqrt 2 + Real.sqrt Cg / S.ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / S.ρ) ≤ 1 →
    (Ci / Cg) * ((S.s.val ^ 2)⁻¹ * (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4)) * d +
      (6 * S.ρ^2 + S.ρ^4) * ‖p.y.val‖) ≤ 1 →
    ∃ (r : p.Finite hw → ℝ) (plane : p.Finite hw → ℕ → Algebra p.G.modes)
      (row : p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[p.T] → ℂ),
    p.ReceivingSigned hw r plane row ∧
    ∀ h₀ k j, Tendsto (fun t =>
      physicalT3UVSectionDerivativeComparison p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix
        (r h₀) (fun w => uvFieldPlanarSectionSites p.sites w.1) t k j -
      physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix
        (r h₀) t k j) 𝓕 (𝓝 0) := by
  intro O r g control hLine hUnary hReserve hSmall
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hc : 4 / S.ε.val ≤ S.markDegree.val :=
    div_le_div_of_nonneg_right (by norm_num) S.ε.property.1.le
  have hρεScale : S.ρ * Real.sqrt S.s.val ≤ S.ε.val⁻¹ := by
    have hsqrt : Real.sqrt S.s.val ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using hs⟩
    exact (mul_le_of_le_one_right hρ.le hsqrt).trans hρε
  let x := (S.s.val ^ 2)⁻¹ * (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4)) * d +
      (6 * S.ρ^2 + S.ρ^4) * ‖p.y.val‖
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hBudget : 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (S.s.val ^ 2)⁻¹ * d +
      (6 * S.ρ ^ 2 + S.ρ ^ 4) * ‖p.y.val‖ ≤ x := by
    dsimp only [x]
    rw [mul_comm (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4))]
  have hRes : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt Cg / S.ρ) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow, ← one_div]
    exact hReserve
  have hSigned := (Classical.choose_spec (physicalT3_uvFieldWindow_derivativeSignedLimits_on_member
      S.ε S.support.val pressure S.H.val S.support.property hpressure S.H.property)).2
    p.cert S.P hCap S.star p.i p.y p.sites S.A S.markDegree hw S.κ hs hη hSpace hc hρ hρε hd
    hbound p.hT p.shape hSize p.G p.frame p.hf p.member_eq control hLine x hx hBudget hSmall hRes
  choose rNative plane row hNative using hSigned
  refine ⟨rNative, plane, row, ?_, ?_⟩
  · intro h₀
    rcases p with ⟨hβ, ξ, i, y, hy, sites, T, hT, hN, hShape, G, hTwist, frame, hf, hyf, m, ix⟩
    change m = Fintype.card (JetLeg × (Pt ⧸ Γ[T])) at hm
    subst m
    change ix = (Fintype.equivFin (JetLeg × (Pt ⧸ Γ[T]))).symm at hix
    subst ix
    exact hNative h₀
  · intro h₀
    have hSmall' : (Ci / Cg) * x / 2 < 1 :=
      (div_le_div_of_nonneg_right hSmall (by norm_num)).trans_lt (by norm_num)
    exact p.sectionExhaustion_of_outputBounds (rNative h₀) S.κ hs hρ hη hSpace hρεScale hd hbound
      control hLine hUnary hReserve hSmall'

/-- The correction-shell and absolute-output estimates needed uniformly before
choosing a torus, grid, frame or finite receiving point. -/
structure S8NativeReceiverAnalyticBounds (S : S8Selection F W) : Prop where
  reserves : ∃ η Ci Cg Cp : ℝ,
    0 < η ∧ 2 * S.κ.val * Real.sqrt S.s.val + η ≤ S.A.val ∧
    1 / Real.sqrt 2 + Real.sqrt Cg / S.ρ ≤ 4/5 ∧
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / S.ρ) ≤ 1 ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
    ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
    let O := S.P.O i y
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
      (coefficientRgSlopeMemSlice F.range ξ.property β))
    Nonempty (JetKernelTreeShellControl g S.κ.val r Ci Cg) ∧
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight S.κ.val r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) ∧
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ n (root : Fin (2*n)),
        (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q S.P.packingSize (S.P.packing i)
              (S.P.K i) y (fun _ => 1) S.markDegree.val (firstTreeWindowSite sites n) t)
            (firstTreeWindowOutput sites n) S.A.val root) ≤ ENNReal.ofReal d) ∧
      (Ci / Cg) * ((S.s.val ^ 2)⁻¹ * (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4)) * d +
        (6 * S.ρ^2 + S.ρ^4) * ‖y.val‖) ≤ 1

/-- The selector's spatial and Gram reserves turn the absolute-output estimate
into the analytic hypotheses of the receiver. -/
theorem s8NativeReceiverAnalyticBounds_of_outputBounds
    (S : S8Selection F W) (pressure : Pos) (hGuards : S8SelectedReceiverGuards S pressure)
    (hOutput : ∀ d : ℝ, 0 < d → ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
        (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      ∀ n (root : Fin (2*n)),
        (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q S.P.packingSize (S.P.packing i)
              (S.P.K i) y (fun _ => 1) S.markDegree.val (firstTreeWindowSite sites n) t)
            (firstTreeWindowOutput sites n) S.A.val root) ≤ ENNReal.ofReal d) :
    S8NativeReceiverAnalyticBounds S := by
  obtain ⟨Ci, Cg, Cp, hCi, hCg, hGram, hShell⟩ := hGuards.correctionShell
  let η := S.A.val - 2 * S.κ.val * Real.sqrt S.s.val
  have hη : 0 < η := sub_pos.mpr hGuards.spatialMargin
  have hSpace : 2 * S.κ.val * Real.sqrt S.s.val + η ≤ S.A.val := by
    dsimp only [η]
    linarith
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hSqrt : 1 / Real.sqrt 2 ≤ 11/15 := by
    have h : (15/11 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith
  have hFraction : Real.sqrt Cg / S.ρ ≤ 1/16 := by
    rw [div_le_iff₀ hρ]
    linarith
  let L := (S.s.val ^ 2)⁻¹ * (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4))
  let B := 6 * S.ρ^2 + S.ρ^4
  have hL : 0 < L := by dsimp only [L]; positivity [S.s.property]
  have hB : 0 < B := by dsimp only [B]; positivity
  let target := Cg / (2 * Ci)
  have htarget : 0 < target := by dsimp only [target]; positivity
  let d := target / L
  have hd : 0 < d := div_pos htarget hL
  have hScale := firstBulkRate_tendsto_zero S.Cd.val S.cd.val S.cd.property
  have hSmallEventually := hScale.eventually_le_const
    (show 0 < target / (B * (S.Y + 1)) by positivity [S.yNonneg])
  have hLmul : L * d = target := mul_div_cancel₀ _ hL.ne'
  have hTargetMul : (Ci / Cg) * (target + target) = 1 := by
    dsimp only [target]
    field_simp
    <;> ring
  refine ⟨η, Ci, Cg, Cp, hη, hSpace, by linarith, by linarith, ?_⟩
  filter_upwards [hOutput d hd, hSmallEventually] with β hOutput hSmall
  intro hβ ξ i y sites hy
  obtain ⟨hControl, hLine⟩ := hShell i y
  refine ⟨hControl, hLine, d, hd.le, hOutput hβ ξ i y sites, ?_⟩
  have hδ : 0 ≤ coefficientRgMovingScale S.Cd.val S.cd.val β :=
    mul_nonneg S.Cd.property.le (Real.exp_pos _).le
  have hY : B * ‖y.val‖ ≤ target := calc
    _ ≤ B * (S.Y * coefficientRgMovingScale S.Cd.val S.cd.val β) :=
      mul_le_mul_of_nonneg_left hy hB.le
    _ ≤ B * ((S.Y + 1) * coefficientRgMovingScale S.Cd.val S.cd.val β) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hδ) hB.le
    _ ≤ target := by
      rw [← mul_assoc, mul_comm]
      exact (le_div_iff₀ (by positivity [S.yNonneg] : 0 < B * (S.Y + 1))).mp hSmall
  change (Ci / Cg) * (L * d + B * ‖y.val‖) ≤ 1
  rw [hLmul, ← hTargetMul]
  exact mul_le_mul_of_nonneg_left (show target + B * ‖y.val‖ ≤ target + target by linarith only [hY])
    (by positivity)

/-- The shell-zero receiver uses the frame from the selected chart and its nearest
modes, with unit cumulative normalization. The shell-zero reads use its family and
member. The native comparison constructs its own terminal normalization, as in
`physicalT3_nativePreparedUVSeed_iff_of_frame`. -/
theorem s8NativeSectionReceiver_afterFloor_of_analyticBounds
    (S : S8Selection F W) (pressure : Pos) (N : ℕ)
    (hGuards : S8SelectedReceiverGuards S pressure)
    (hAnalytic : S8NativeReceiverAnalyticBounds S) :
    ∃ Nframe ≥ N, ∀ Nseed ≥ Nframe, S8NativeSectionReceiver S Nseed := by
  let : JetSamplingKernel := lastMode_commonF54SamplingKernel
  obtain ⟨Nsize, hNsize⟩ := exists_nat_gt (2 * S.H.val)
  obtain ⟨Nframe, hNframe, hFrame⟩ := s8NativeFrame_and_canonicalCoordinates_afterFloor
    S (max N Nsize) hGuards.frameCap hGuards.exactScale hGuards.exactParameter
  obtain ⟨η, Ci, Cg, Cp, hη, hSpace, hUnary, hReserve, hBounds⟩ := hAnalytic.reserves
  refine ⟨Nframe, (le_max_left ..).trans hNframe, fun Nseed hSeed => ?_⟩
  unfold S8NativeSectionReceiver
  filter_upwards [hBounds] with β hBounds
  intro hβ ξ i y sites hy hw T hT hSize hShape G hTwist
  obtain ⟨⟨control⟩, hLine, d, hd, hOutput, hSmall⟩ := hBounds hβ ξ i y sites hy
  let D := physicalKernelChart (movingNativeChart (S.P.O i y)) false
  let u (j : ℕ) : KernelState D j := (fun _ => ((0, 0, 0), 0), JetKernel.zero D.p)
  have hZ (j : ℕ) :
      criticalComplexCumulativeNormalization (physicalShellRatio (u j).1) j ≠ 0 := by
    have hZero : physicalShellRatio (u j).1 = fun _ => 0 := by
      funext n
      simp [u, physicalShellRatio]
    rw [hZero]
    have hOne (n : ℕ) : criticalComplexCumulativeNormalization (fun _ => 0) n = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [criticalComplexCumulativeNormalization, ih, add_zero, mul_one]
    rw [hOne]
    exact one_ne_zero
  obtain ⟨frame, hf, ix, hyf, rfl⟩ := hFrame i y u hZ (hSeed.trans hSize) hShape G
  let p : S8SelectorPoint S Nseed β :=
    ⟨hβ, ξ, i, y, hy, sites, T, hT, hSize, hShape, G, hTwist, frame, hf, hyf,
      Fintype.card (JetLeg × (Pt ⧸ Γ[T])), (Fintype.equivFin _).symm⟩
  refine ⟨frame, hf, hyf, p.m, p.ix, ?_⟩
  have hSizeReal : 2 * S.H.val < (T.scale : ℝ) := by
    refine hNsize.trans_le ?_
    exact_mod_cast (le_max_right N Nsize).trans (hNframe.trans (hSeed.trans hSize))
  exact p.receivingSigned_and_exhaustion_of_bounds hw rfl rfl
    pressure.val pressure.property hGuards.signedCap hSizeReal hGuards.scale_le_one hη
    hSpace hGuards.degree_le hd hOutput control hLine hUnary hReserve hSmall

/-- The common selector guards produce the joint receiver. The smaller analytic
weight is used only in bounding the absolute series. The signed kernel, its
finite read and both derivative windows are on the original packet. -/
theorem s8NativeSectionReceiver_afterFloor_of_selectedGuards
    (S : S8Selection F W) (pressure : Pos) (N : ℕ)
    (hGuards : S8SelectedReceiverGuards S pressure) :
    ∃ Nframe ≥ N, ∀ Nseed ≥ Nframe, S8NativeSectionReceiver S Nseed := by
  obtain ⟨a, ha, hSpace, hOutput⟩ := hGuards.absoluteOutput
  let S' : S8Selection F W := { S with A := a }
  have hGuards' : S8SelectedReceiverGuards S' pressure := by
    refine ⟨hGuards.frameCap, hGuards.signedCap, hGuards.exactScale, hGuards.exactParameter,
      hGuards.scale_le_one, hGuards.degree_le, hGuards.correctionShell, hSpace,
      ⟨a, le_rfl, hSpace, hOutput⟩, ?_⟩
    filter_upwards [hGuards.markedBudget] with β hMark
    intro hβ ξ i y sites Q
    exact (vacuumPlanar_memberMarkedNorm_mono _ a S.A S.markDegree 0 ha).trans
      (hMark hβ ξ i y sites)
  obtain ⟨Nframe, hNframe, hReceiver⟩ := s8NativeSectionReceiver_afterFloor_of_analyticBounds
    S' pressure N hGuards' (s8NativeReceiverAnalyticBounds_of_outputBounds S' pressure hGuards' hOutput)
  refine ⟨Nframe, hNframe, fun Nseed hSeed => ?_⟩
  filter_upwards [hReceiver Nseed hSeed] with β hReceiver
  intro hβ ξ i y sites hy hw T hT hSize hShape G hTwist
  have hw' : S8MarkedAt (S := S') hβ ξ i y sites :=
    (vacuumPlanar_memberMarkedNorm_mono _ a S.A S.markDegree 0 ha).trans_lt hw
  obtain ⟨frame, hf, hyf, m, ix, r, plane, row, hSigned, hExhaust⟩ :=
    hReceiver hβ ξ i y sites hy hw' hT hSize hShape G hTwist
  exact ⟨frame, hf, hyf, m, ix, r, plane, row, hSigned, hExhaust⟩

/-- The long-principal selection, causal endpoint and native comparison share
one receiver. The floor can be raised before the temperature is chosen. -/
theorem s8Selection_exists_withLongPrincipalAndNativeReceiver
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (p : Pos) (N : ℕ) (budget : ℝ≥0) (rate : Pos)
      (lo I c₁ cΓ C : ℝ),
      S.H = H ∧ S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p.val / 32) * F.D.c₀ ∧
      (∀ i : W.weights, p.val ≤ freeDimerPressure i.val) ∧
      0 < budget ∧ 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      S8SelectedNativeComparison S lo I c₁ cΓ ∧ S8SelectedCausalMatch S C ∧
      (∀ ξ : F.K, ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, ∃ T ∈ (F.D.slice β).tori, n ≤ T.scale) ∧
      ∀ Nseed ≥ N, LongPrincipalInput S.P (fun β (x : S8ReceiverTuple S Nseed β) => x.p.T)
        (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate ∧
        S8NativeSectionReceiver S Nseed := by
  obtain ⟨S, _, _, _, _, _, _, p, _, _, N, budget, rate, hH, _, _, _, _, _, hp, _, _, _, _, _, _,
    _, _, _, _, hcd, hcdp, hPressure, _, _, _, hBudget, _, _, hEntry,
    ⟨⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, hComparison⟩, ⟨C, hC, hMatch⟩⟩, hp', hGuards⟩ :=
    s8Selection_exists_equalChartHalves_withLongPrincipalAndNativeComparison F hF W hexistence
      hparity hbulk hBrouwer hPrinted H hShape
  obtain ⟨Nframe, hNframe, hReceivers⟩ :=
    s8NativeSectionReceiver_afterFloor_of_selectedGuards S ⟨p, hp'⟩ N hGuards
  refine ⟨S, ⟨p, hp⟩, Nframe, budget, rate, lo, I, c₁, cΓ, C, hH, hcd, hcdp,
    fun i => (hPressure i).1, hBudget, hlo, hI, hc₁, hcΓ, hC, hComparison, hMatch, ?_, ?_⟩
  · intro ξ
    exact eventually_exists_torus_ge_scale hF.1 ⟨ξ.val, ξ.property⟩ hF.2.2.2
  · intro Nseed hN
    exact ⟨(hEntry Nseed (hNframe.trans hN)).1, (hEntry Nseed (hNframe.trans hN)).2,
      hReceivers Nseed hN⟩

end TiltedIsing.Impl.RG.Packet3
