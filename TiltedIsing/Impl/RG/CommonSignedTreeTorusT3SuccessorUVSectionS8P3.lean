-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceFrame
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSpectrum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionWindowLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedDegree

/-! # On the receiver's S-8 selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local instance s8P3OccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))
local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}

/-- A uniform frame floor on the supplied member, with the canonical enumeration of
finite jet coordinates. The frame uses the normalization of the given native history. -/
theorem s8NativeFrame_and_canonicalCoordinates_afterFloor
    (S : S8Selection F W) (N : ℕ)
    (hFrame : S.s.val ≤ Classical.choose (physicalT3_nativeFrame_uniform_on_member_of_separation
      S.support.val S.H.val S.support.property S.H.property))
    (hs : ∀ i, S.s.val ≤ dressedDispersionFamilyExactZeroScale (S.P.fast i).source)
    (hb : ∀ i, S.b ≤ dressedDispersionFamilyExactZeroScale (S.P.fast i).source) :
    ∃ Nframe ≥ N, ∀ (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
    let A := movingNativeChart (S.P.O i y)
    ∀ (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    (∀ j, criticalComplexCumulativeNormalization (physicalShellRatio (u j).1) j ≠ 0) →
    ∀ {T : RGTorusShape}, Nframe ≤ T.scale → rgTorusShapeNorm T ≤ S.H.val →
    ∀ (G : CoefficientRgSampledPhysicalGrid T),
    ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = S.P.fast i)
      (ix : Fin (Fintype.card (JetLeg × (Pt ⧸ Γ[T]))) ≃ JetLeg × (Pt ⧸ Γ[T])),
      (hf ▸ frame.member : DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y ∧
      ix = (Fintype.equivFin _).symm := by
  let frameSpec := physicalT3_nativeFrame_uniform_on_member_of_separation
    S.support.val S.H.val S.support.property S.H.property
  obtain ⟨lo, _, hProvider⟩ := (Classical.choose_spec frameSpec).2
  obtain ⟨Nframe, hProvider⟩ := hProvider S.P hFrame
  obtain ⟨_, _, _, _, _, _, _, hSpectrum⟩ :=
    physicalT3_nativeSpectrum_of_exactZeroGuards S.P S.H.val S.H.property hs hb
  refine ⟨max N Nframe, le_max_left .., ?_⟩
  intro i y A u hZ T hN hShape G
  obtain ⟨frame, hf, _, hy, _⟩ :=
    hProvider i y (hSpectrum i y).2.1 ((le_max_right ..).trans hN) hShape G u hZ
  exact ⟨frame, hf, (Fintype.equivFin _).symm, hy, rfl⟩

/-- The ordinary output bound produces the absolute member envelope for section
exhaustion at the supplied signed-window radius. -/
theorem S8SelectorPoint.sectionExhaustion_of_outputBounds
    {S : S8Selection F W} {N : ℕ} {β : ℝ} (p : S8SelectorPoint S N β) (rNative : ℝ)
    (κ : Pos) {ρ η d Ci Cg Cp : ℝ}
    (hs : S.s.val ≤ 1) (hρ : 0 < ρ) (hη : 0 < η)
    (hSpace : 2 * κ.val * Real.sqrt S.s.val + η ≤ S.A.val)
    (hρε : ρ * Real.sqrt S.s.val ≤ S.ε.val⁻¹) (hd : 0 ≤ d)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm p.cert S.P.packingSize (S.P.packing p.i)
            (S.P.K p.i) p.y (fun _ => 1) S.markDegree.val (firstTreeWindowSite p.sites n) t)
          (firstTreeWindowOutput p.sites n) S.A.val root) ≤ ENNReal.ofReal d) :
    let O := S.P.O p.i p.y
    let r := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    JetKernelTreeShellControl g κ.val r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ.val r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * ((S.s.val ^ 2)⁻¹ * (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4)) * d +
      (6 * ρ^2 + ρ^4) * ‖p.y.val‖) / 2 < 1 →
    ∀ k j, Tendsto (fun t =>
      physicalT3UVSectionDerivativeComparison p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix
        rNative (fun w => uvFieldPlanarSectionSites p.sites w.1) t k j -
      physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix rNative t k j)
      𝓕 (𝓝 0) := by
  intro O r g control hPoint hUnary hReserve hSmall
  have hOuterScale := congrArg Subtype.val (S.P.chart p.i p.y).1
  change O.shell.dStar.val = S.s.val at hOuterScale
  have hrOuter : r = O.shell.dStar.val := by simp only [r, infraredScale, pow_zero, div_one]
  have hr := hrOuter.trans hOuterScale
  have hc : 4 / S.ε.val ≤ S.markDegree.val := by
    exact div_le_div_of_nonneg_right (by norm_num) S.ε.property.1.le
  let u := (S.s.val ^ 2)⁻¹ * ((16 * (1 + 4 / η ^ 2 + 24 / η ^ 4)) * d)
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  obtain ⟨hE, hBudget, _⟩ := vacuumPlanarOuterOrdinaryInteraction_normAt_le_of_scaledDegree
    p.cert (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y S.A S.markDegree
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) S.ε S.s κ η ρ
    hs hη hSpace hc hρ.le hρε _ ENNReal.ofReal_ne_top hbound
  let E := (vacuumPlanarOuterOrdinaryInteraction p.cert (S.P.K p.i) S.P.packingSize
    (S.P.packing p.i) p.sites p.y S.A S.markDegree (movingNativeScale O.shell.dStar) O.shell.p
    (physicalT2_nativeSeparated O) hE).toJetKernel
  have hEbudget : E.normAt κ.val ρ S.s.val ≤ ENNReal.ofReal u := by
    dsimp only [u]
    rw [ENNReal.ofReal_mul (show 0 ≤ (S.s.val ^ 2)⁻¹ by positivity),
      ENNReal.ofReal_mul (show 0 ≤ 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) by positivity)]
    exact hBudget
  have hEbudget' : E.normAt κ.val ρ r ≤ ENNReal.ofReal u := by
    rw [hr]
    exact hEbudget
  let A := vacuumPlanarCompensatedEnvelope E
    (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet p.y.val))
  have hA : A.normAt κ.val ρ r ≤ ENNReal.ofReal (u + (6 * ρ^2 + ρ^4) * ‖p.y.val‖) := by
    have h := vacuumPlanarCompensatedEnvelope_normAt_le_of_ordinaryBudget E p.y.val
      control.scale_pos le_rfl hEbudget' hu
    change (vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p r (coefficientRgCompensatingJet p.y.val))).normAt κ.val ρ r ≤ _ at h
    rw [hrOuter] at h ⊢
    exact h
  have hSpatial : κ.val * Real.sqrt r ≤ S.A.val := by
    rw [hr]
    linarith [mul_nonneg κ.property.le (Real.sqrt_nonneg S.s.val)]
  have hScale : r ≤ 1 := by rwa [hr]
  refine physicalT3_uvSectionDerivativeComparison_tendsto_exact_of_memberEnvelope p.cert S.P p.i p.y
    p.sites S.A S.markDegree _ ENNReal.ofReal_ne_top hbound E ?_ p.hT p.G p.frame p.ix rNative hρ
    control hPoint hSpatial hScale (hA.trans_lt ENNReal.ofReal_lt_top) hUnary hReserve ?_
  · exact vacuumPlanarOuterOrdinaryInteraction_value_norm p.cert (S.P.K p.i) S.P.packingSize
      (S.P.packing p.i) p.sites p.y S.A S.markDegree (movingNativeScale O.shell.dStar) O.shell.p
      (physicalT2_nativeSeparated O) hE
  · have hNorm := ENNReal.toReal_le_of_le_ofReal (by positivity) hA
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm
      (div_nonneg control.line_pos.le control.gram_pos.le)) (by norm_num)).trans_lt ?_
    simpa only [u, mul_assoc] using hSmall

/-- On each admissible torus and grid, supply the frame, field coordinates and
signed-window witnesses on the prescribed marked source. -/
@[expose] def S8NativeSectionReceiver (S : S8Selection F W) (Nseed : ℕ) : Prop :=
  ∀ᶠ β : ℝ in atTop,
  ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
  ∀ (hy : ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
    (hw : S8MarkedAt hβ ξ i y sites),
  ∀ {T : RGTorusShape} (hT : T ∈ (F.D.slice β).tori) (hSize : Nseed ≤ T.scale)
    (hShape : rgTorusShapeNorm T ≤ S.H.val) (G : CoefficientRgSampledPhysicalGrid T)
    (hTwist : IsUnitTwist G.twist),
  ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = S.P.fast i)
    (hyf : (hf ▸ frame.member :
      DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y)
    (m : ℕ) (ix : Fin m ≃ JetLeg × (Pt ⧸ Γ[T])),
  let p : S8SelectorPoint S Nseed β :=
    ⟨hβ, ξ, i, y, hy, sites, T, hT, hSize, hShape, G, hTwist, frame, hf, hyf, m, ix⟩
  ∃ (r : p.Finite hw → ℝ) (plane : p.Finite hw → ℕ → Algebra G.modes)
    (row : p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[T] → ℂ),
    p.ReceivingSigned hw r plane row ∧
    ∀ h₀ k j, Tendsto (fun t =>
      physicalT3UVSectionDerivativeComparison p.cert S.P i y sites hT G frame ix
        (r h₀) (fun w => uvFieldPlanarSectionSites sites w.1) t k j -
      physicalT3UVSignedDerivativeWindow p.cert S.P i y sites hT G frame ix (r h₀) t k j) 𝓕 (𝓝 0)

/-- The long-native cap is available above the pressure threshold of the chosen temperature. -/
abbrev S8LongNativeInputAfterFloor (S : S8Selection F W) (N : ℕ) (rate budget : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange,
    ∃ Nsite : ℕ, ∀ x : S8ReceiverTuple S (max N Nsite) β,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
        budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 1)

/-- The native omission cap holds above its site threshold at the chosen temperature. -/
abbrev S8NativeOmissionInputAfterFloor (S : S8Selection F W) (N : ℕ) (rate budget : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange,
    ∃ Nsite : ℕ, ∀ x : S8ReceiverTuple S (max N Nsite) β,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
        budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 4)

/-- The S-8 windows give the conditional comparison for every tuned source on the
shared selection. After choosing the temperature, combine the receiver floor
with both site thresholds and the caller's seed. -/
theorem physicalT3_nativeZeroSource_on_s8Selection_of_sectionCaps_and_matchedEndpoint
    (S : S8Selection F W) (N : ℕ) (lo I c₁ cΓ : ℝ)
    (hComparison : S8SelectedNativeComparison S lo I c₁ cΓ)
    (principalBudget : ℝ≥0) (principalRate : Pos)
    (hPrincipal : LongPrincipalInput S.P T₈[S,N] Rows₈[S,N]
      S.κ S.ρ S.Cd S.cd principalRate principalBudget)
    (hReceivers : S8NativeSectionReceiver S N)
    (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos)
    (Buv C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r) :
    let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
    let rates' := Function.update rates 2 principalRate
    let R := s8ComponentRate S rates'
    S8PositiveEvenReadback S N →
    ShortInput S.P T₈[S,N] Rows₈[S,N] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
    S8LongNativeInputAfterFloor S N (R 1) (B 1) →
    ExceptionalInput S.P T₈[S,N] Rows₈[S,N] S.κ S.ρ S.Cd S.cd (R 3) (B 3) →
    S8NativeOmissionInputAfterFloor S N (R 4) (B 4) →
    (∑ l, B l) < Buv →
    ∃ (Cdet A U g Cr Cu Cq K L : ℝ),
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
      0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
    ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
    ∃ hw : S8MarkedAt hβ ξ i y sites,
      S8NativeMatchedAt hβ ξ i y sites hw C r →
      S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  intro B rates' R hReadback hShort hLong hExceptional hOmission hCB
  have hSum : 0 ≤ ∑ l, B l :=
    Finset.sum_nonneg fun l _ => s8ComponentBudget_nonneg S _ l
  have hPrincipal' : LongPrincipalInput S.P T₈[S,N] Rows₈[S,N]
      S.κ S.ρ S.Cd S.cd (R 2) (B 2) := by
    simpa [R, B, rates', s8ComponentRate, s8ComponentBudget] using hPrincipal
  have hExit := s8PlaneExitInput S N
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, hUg, hCr, hCu, hCq, hK, hL,
    hComparison⟩ := hComparison Buv (s8CommonRate S rates').val C r
      (hSum.trans hCB.le) (s8CommonRate S rates').property hC hr
  refine ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, hUg, hCr, hCu, hCq, hK, hL, ?_⟩
  filter_upwards [hComparison, hReceivers, hReadback, hShort, hLong, hPrincipal',
    hExceptional, hOmission, hExit] with β hComparison hReceivers hReadback hShort hLong
      hPrincipal hExceptional hOmission hExit
  intro hβ Nseed
  obtain ⟨Nsite, hLong⟩ := hLong hβ
  obtain ⟨Nomission, hOmission⟩ := hOmission hβ
  obtain ⟨N₀, hN₀, hPoint⟩ := hComparison hβ (max (max (max N Nsite) (max N Nomission)) Nseed)
  refine ⟨N₀, (le_max_right ..).trans hN₀, ?_⟩
  intro ξ i y sites hy
  obtain ⟨hw, hPoint⟩ := hPoint ξ i y sites hy
  refine ⟨hw, fun hMatched => hPoint hMatched ?_⟩
  intro T hT hSize hShape G hTwist
  have hSites : max (max N Nsite) (max N Nomission) ≤ T.scale := (le_max_left ..).trans hSize
  have hRaised : max N Nsite ≤ T.scale := (le_max_left ..).trans hSites
  have hOmissionFloor : max N Nomission ≤ T.scale := (le_max_right ..).trans hSites
  have hFloor : N ≤ T.scale := (le_max_left ..).trans hRaised
  obtain ⟨frame, hf, hyf, m, ix, rUV, plane, row, hSigned, hExhaust⟩ :=
    hReceivers hβ ξ i y sites hy hw hT hFloor hShape G hTwist
  let p : S8SelectorPoint S N β :=
    ⟨hβ, ξ, i, y, hy, sites, T, hT, hFloor, hShape, G, hTwist, frame, hf, hyf, m, ix⟩
  refine ⟨frame, hf, hyf,
    p.nativeUVReceivingWindows_of_mass S hCB hw rUV plane row hSigned hExhaust ?_⟩
  intro h₀
  let x : S8ReceiverTuple S N β := ⟨p, hw, h₀, ⟨(rUV, plane, row), hSigned⟩⟩
  refine x.mass_of_componentCaps S (Function.update budgets 2 principalBudget) rates'
    (hReadback x) ?_
  intro l
  fin_cases l
  · exact hShort x
  · exact hLong (x.withTorusFloor S hRaised)
  · exact hPrincipal x
  · exact hExceptional x
  · exact hOmission (x.withTorusFloor S hOmissionFloor)
  · exact hExit x

/-- Apply the conditional comparison to the causal matched witness. -/
theorem physicalT3_nativeZeroSource_on_s8Selection_of_sectionCaps
    (S : S8Selection F W) (Nseed : ℕ) (principalBudget : ℝ≥0) (principalRate : Pos)
    (C : ℝ) (hC : 0 ≤ C) (hMatch : S8SelectedCausalMatch S C)
    (hComparison : ∃ lo I c₁ cΓ : ℝ, 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      S8SelectedNativeComparison S lo I c₁ cΓ)
    (hPrincipal : LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed]
      S.κ S.ρ S.Cd S.cd principalRate principalBudget)
    (hReceivers : S8NativeSectionReceiver S Nseed)
    (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos)
    (Buv : ℝ) :
    let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
    let rates' := Function.update rates 2 principalRate
    let R := s8ComponentRate S rates'
    S8PositiveEvenReadback S Nseed →
    ShortInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
    S8LongNativeInputAfterFloor S Nseed (R 1) (B 1) →
    ExceptionalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 3) (B 3) →
    S8NativeOmissionInputAfterFloor S Nseed (R 4) (B 4) →
    (∑ l, B l) < Buv →
    ∃ (lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ), 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
      0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      S8NativeMatchedAt hβ ξ i y sites hw C criticalHistoryExponent ∧
      S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  intro B rates' R hReadback hShort hLong hExceptional hOmission hCB
  obtain ⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, hComparison⟩ := hComparison
  have hr : 0 < criticalHistoryExponent := by norm_num [criticalHistoryExponent]
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, hUg, hCr, hCu, hCq, hK, hL,
    hCompare⟩ := physicalT3_nativeZeroSource_on_s8Selection_of_sectionCaps_and_matchedEndpoint
      S Nseed lo I c₁ cΓ hComparison principalBudget principalRate hPrincipal hReceivers
      budgets rates Buv C criticalHistoryExponent hC hr
      hReadback hShort hLong hExceptional hOmission hCB
  refine ⟨lo, I, c₁, cΓ, Cdet, A, U, g, Cr, Cu, Cq, K, L, hlo, hI, hc₁, hcΓ, hCdet, hA,
    hU, hg, hUg, hCr, hCu, hCq, hK, hL, ?_⟩
  filter_upwards [hCompare, hMatch] with β hCompare hMatch
  intro hβ
  obtain ⟨N₀, hN₀, hPoint⟩ := hCompare hβ Nseed
  refine ⟨N₀, hN₀, ?_⟩
  intro ξ i sites
  obtain ⟨y, hw, hy, hMatched⟩ := hMatch hβ ξ i sites
  obtain ⟨_, hPoint⟩ := hPoint ξ i y sites hy
  exact ⟨y, hw, hy, hMatched, hPoint hMatched⟩

end TiltedIsing.Impl.RG.Packet3
