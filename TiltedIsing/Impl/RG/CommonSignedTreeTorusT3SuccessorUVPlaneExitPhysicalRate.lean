-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSiteRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalAnchorCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalColdAssembly
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The plane-exit cap at the stretched-exponential rate, on a member

`uvPlaneExit_canonicalCell_coeffMass_le_of_rate` combines
`uvPlaneExit_canonicalCell_coeffMass_le_of_patchGram` with
`uvPlaneExit_hsite_rate_on_member` (the primitive activity budget at the rate
`C * exp(-c₁ * β^(2/5))`, the Gram representation, the determinant regularity), with the cold
smallness `hθ`, `hbcold` (which hold for large `β` since the budget and the compensator vanish), and
with the polynomial bound on the number of anchors. Its remaining hypotheses are the three constants
inequalities `hrad`, `hext`, `hrowexp`, `hgcold` and the source merger row bounds `G'`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

theorem uvPlaneExit_rate_tendsto_zero (K C c₁ : ℝ) (hc₁ : 0 < c₁) :
    Tendsto (fun β : ℝ => K * (C * Real.exp (-c₁ * Real.rpow β (2 / 5)))) atTop (𝓝 0) := by
  simpa using (firstBulkRate_tendsto_zero C c₁ hc₁).const_mul K

theorem uvPlaneExit_cold_eventually (A₁ C₁ c₁ A₂ C₂ c₂ bound : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hb : 0 < bound) : ∀ᶠ β : ℝ in atTop,
      A₁ * (C₁ * Real.exp (-c₁ * Real.rpow β (2 / 5))) +
        A₂ * (C₂ * Real.exp (-c₂ * Real.rpow β (2 / 5))) < bound := by
  have h := (uvPlaneExit_rate_tendsto_zero A₁ C₁ c₁ h₁).add (uvPlaneExit_rate_tendsto_zero A₂ C₂ c₂ h₂)
  rw [add_zero] at h
  exact h.eventually (gt_mem_nhds hb)

/-- The radius inequality `hrad` and the Gram smallness `hgcold` are simultaneously satisfiable by a
positive `t` exactly when `2048 * Cg * s * (128 * e * max 1 M)^2 <= pr^2 * sc`. The two sides scale
alike in the cutoff scale (`sc = C.scale = support * s_member` and `s` is proportional to the member
scale), so this is an inequality between constants, not a smallness of the scale. -/
theorem uvPlaneExit_hrad_hgcold_iff {pr M sc s Cg : ℝ} {unit : ℂ} (hpr : 0 < pr) (hM : 0 ≤ M)
    (hsc : 0 < sc) (hsc1 : sc ≤ 1) (hu : ‖unit‖ = Real.sqrt sc) (hCg : 0 < Cg) (hs : 0 < s) :
    (∃ t : ℝ, 0 < t ∧
      pr / 16 + 2 * (((2 * (t * max ‖unit‖ ‖unit⁻¹‖)) * max 1 M) * 2 * Real.exp 1) ≤ pr / 8 ∧
      1024 * Cg * s ≤ t ^ 2 / 2) ↔
    2048 * Cg * s * (128 * Real.exp 1 * max 1 M) ^ 2 ≤ pr ^ 2 * sc := by
  have hq : 0 < Real.sqrt sc := Real.sqrt_pos.mpr hsc
  have hq2 : Real.sqrt sc ^ 2 = sc := Real.sq_sqrt hsc.le
  have hq1 : Real.sqrt sc ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hsc1
  have hmax : max ‖unit‖ ‖unit⁻¹‖ = (Real.sqrt sc)⁻¹ := by
    rw [norm_inv, hu]
    exact max_eq_right (hq1.trans ((one_le_inv₀ hq).mpr hq1))
  have hm : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hE : 0 < Real.exp 1 := Real.exp_pos _
  have hX : 0 < 128 * Real.exp 1 * max 1 M := by positivity
  have hrad_iff : ∀ t : ℝ, pr / 16 + 2 * (((2 * (t * max ‖unit‖ ‖unit⁻¹‖)) * max 1 M) * 2 *
      Real.exp 1) ≤ pr / 8 ↔ 128 * Real.exp 1 * max 1 M * t ≤ pr * Real.sqrt sc := by
    intro t
    rw [hmax]
    have h : 2 * (((2 * (t * (Real.sqrt sc)⁻¹)) * max 1 M) * 2 * Real.exp 1) =
        (8 * Real.exp 1 * max 1 M * t) / Real.sqrt sc := by
      field_simp; ring
    rw [h]
    constructor
    · intro h1
      have h2 : (8 * Real.exp 1 * max 1 M * t) / Real.sqrt sc ≤ pr / 16 := by linarith
      rw [div_le_iff₀ hq] at h2
      linarith
    · intro h1
      have h2 : (8 * Real.exp 1 * max 1 M * t) / Real.sqrt sc ≤ pr / 16 := by
        rw [div_le_iff₀ hq]; linarith
      linarith
  constructor
  · rintro ⟨t, ht, hr, hg⟩
    have hr' := (hrad_iff t).mp hr
    have h0 : 0 ≤ 128 * Real.exp 1 * max 1 M * t := by positivity
    have h1 := pow_le_pow_left₀ h0 hr' 2
    have h2 : 2048 * Cg * s ≤ t ^ 2 := by linarith
    calc 2048 * Cg * s * (128 * Real.exp 1 * max 1 M) ^ 2
        ≤ t ^ 2 * (128 * Real.exp 1 * max 1 M) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (128 * Real.exp 1 * max 1 M * t) ^ 2 := by ring
      _ ≤ (pr * Real.sqrt sc) ^ 2 := h1
      _ = pr ^ 2 * sc := by rw [mul_pow, hq2]
  · intro h
    refine ⟨pr * Real.sqrt sc / (128 * Real.exp 1 * max 1 M), by positivity, ?_, ?_⟩
    · rw [hrad_iff]
      apply le_of_eq
      field_simp
    · have h3 : (pr * Real.sqrt sc / (128 * Real.exp 1 * max 1 M)) ^ 2 =
          pr ^ 2 * sc / (128 * Real.exp 1 * max 1 M) ^ 2 := by
        rw [div_pow, mul_pow, hq2]
      rw [h3]
      have h4 : 2048 * Cg * s ≤ pr ^ 2 * sc / (128 * Real.exp 1 * max 1 M) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact h
      linarith

/-- The plane-exit cap with the stretched-exponential rate, on a member.

The constants `u`, `L`, `M`, `Cr`, `cr` precede the temperature, the parameter, the torus and the
window. For every large `β` and every exit built from the member `i`, the sum of the coefficient norms
over the exit support of positive fast degree is at most
`W' * K * (Cr * exp (-cr * β^(2/5))) * exp (-(rr/2) * sqrt (T.scale * s))`, with `rr` the consumer's
rate before halving and `W'` independent of the window `V` (it depends on the torus only through the
grid `G`). -/
theorem uvPlaneExit_canonicalCell_coeffMass_le_of_rate
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Wset : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember Wset support sm b) {pr : ℝ} (hpr : 0 < pr)
    (hpressure : ∀ i : Wset.weights, pr ≤ freeDimerPressure i.val)
    {κ s c Ci Cg Cp t : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (ht : 0 < t) (hs0 : 0 < s) (unit : ℂ)
    (hrad : pr / 16 + 2 * (((2 * (t * max ‖unit‖ ‖unit⁻¹‖)) * max 1 P.C.externalMass) * 2 *
      Real.exp 1) ≤ pr / 8)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ P.C.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ P.C.rowExponent)
    (hgcold : 1024 * Cg * s ≤ t ^ 2 / 2) :
    ∃ (u : ℝ) (L : ℕ+) (M : Wset.weights → Dimers.PlaneHoneycombMatching) (Cr cr : ℝ),
    0 < Cr ∧ 0 < cr ∧ ∀ {ι : Type*} [DecidableEq ι] (Y Cd cd : ℝ), 0 ≤ Y → 0 ≤ Cd → 0 < cd →
    ∀ᶠ β : ℝ in atTop,
    let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : Wset.weights) (z : DressedSourceParameter sm.val b)
      {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
      (O D' : AdaptedInfraredCutoffData) (E : Finset CoefficientRgEdge)
      {n nb : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
      (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (root : HexCoord)
      (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
        momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4)
      (hs : ∀ q : X[T], ∀ b' : Bool,
        site (loc (physicalT3UVMatchedSiteLift T root q, b')) =
          torusFirstStepModeCoordinates (physicalT3UVMatchedSiteLift T root q))
      {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter) (g : JetKernelOneStepPairingData p)
      (G' : SourceMergerRowBounds (sourceRGRescaledPairing g s) (κ + 2 * c) s Ci Cg Cp)
      (hy : ‖y‖ ≤ Y * coefficientRgMovingScale Cd cd β)
      (tag : TorusFirstTreesPlanarInput → ι)
      (A₀ : AdaptedInfraredCutoffData) (V₀ : JetKernel A₀.shell.p)
      (l₀ : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (j : ℕ)
      (u' : Fin 4 → JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)),
    ∃ W' : ℝ, 0 ≤ W' ∧ W' ≤ uvPlaneWedgeConstant G ∧ ∀ {m : ℕ} (F' : PhysicalT3PlanePrefixCutoff) (V : Finset Pt)
      (ix : Fin m ≃ JetLeg × V) (pin : Fin 4) (I : Finset (Fin (2 * 2))),
      let exit := uvPlaneTaggedSectionMaskComplement F'.correction
        (uvPlaneCellWindow F'.correction
          (uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root))) g
        (physicalT3TaggedPlaneFastRaw (fun a a' => (P.K i).covariance.kernel z (site a - site a')) loc
          (firstStepGaussianLinearGeneratorMap
            (fun (a : Fin n) (k : Fin nb) =>
              unit * (P.K i).externalKernel z (site a - -firstTreeWindowSite sites nb k))
            (fun (a : Fin n) (k : Fin nb) =>
              unit⁻¹ * (P.K i).externalKernel z (-firstTreeWindowSite sites nb k - site a)))
          inputs (physicalTorusOuterPlanarAmplitude D β ξ T (P.cut i)
            (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)))
          tag orders sites (JetKernel.localize p s (coefficientRgCompensatingJet y))) V ix
        ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u').comp
          ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I
      (∑ ν ∈ exit.support.filter uvPlaneFastDegreePos, ‖exit.coeff ν‖) ≤
        W' * ((19 + 48 * (F.shapeConstant / (2 * s)) ^ 2 *
            (2 / ((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant)))) ^ 4) *
          (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
            Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8))) *
        (Cr * Real.exp (-cr * Real.rpow β (2 / 5))) *
          Real.exp (-(((c / 2) * Real.sqrt (1 / (24 * F.shapeConstant))) / 2) *
            Real.sqrt ((T.scale : ℝ) * s)) := by
  classical
  have hηpos : 0 < pr / 16 := by positivity
  have hM0 : 0 ≤ P.C.externalMass := P.C.externalMass_pos.le
  obtain ⟨u, L, M, C, c₁, hu, hC, hc₁, hR⟩ := uvPlaneExit_hsite_rate_on_member F hexistence hparity P
    hpr hpressure κ s c (pr / 16) (2 * (t * max ‖unit‖ ‖unit⁻¹‖)) P.C.externalMass hηpos
    (by positivity) hrad
  have hv : 0 < pr / 4 / 16 := by positivity
  have hE0 : 0 < Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) := Real.exp_pos _
  refine ⟨u, L, M, Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C, c₁,
    by positivity, hc₁, ?_⟩
  intro ι _ Y Cd cd hY hCd hcd
  have hθev := uvPlaneExit_cold_eventually (32 * Real.exp 2 * P.C.rowMass / (pr / 4 / 16))
    (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C) c₁ 0 0 c₁ (1 / 4) hc₁ hc₁
    (by norm_num)
  have hbev := uvPlaneExit_cold_eventually
    (512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (6 * P.C.externalMass))
    (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C) c₁
    (512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (7 * t ^ 2 * s * Y)) Cd cd (t ^ 2 / 2) hc₁ hcd
    (by positivity)
  filter_upwards [hR, hθev, hbev] with β hR hθ hb
  intro D hβ ξ hξ Q i z T hT G O D' E n nb site loc sites inputs orders root hroot hs' p y g G' hy
    tag A₀ V₀ l₀ j u'
  obtain ⟨Wg, Bg, hGram, hdet, hsite⟩ := hR hβ ξ hξ Q i z
  have hH := F.shapeConstant_bound β hβ
  have hHpos : 0 < F.shapeConstant := lt_of_lt_of_le D.shapeConstant_pos hH
  have hKA : ∀ x, (P.K i).covariance.kernel z x =
      dressedSourceFastSpatialMatrixElement (P.fast i) z x := P.covariance_eq i z
  have hw : (P.K i).weights = (P.cut i).cutoff.weights := by
    rw [P.weight_eq i, P.cut_eq i]; rfl
  have hd0 : 0 ≤ Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
      Real.exp (-c₁ * Real.rpow β (2 / 5)) := by positivity
  have hθ' : 4 * (8 * Real.exp 2 * P.C.rowMass *
      (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
        Real.exp (-c₁ * Real.rpow β (2 / 5))) / (pr / 4 / 16)) ≤ 1 / 4 := by
    calc _ = 32 * Real.exp 2 * P.C.rowMass / (pr / 4 / 16) *
          (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
            Real.exp (-c₁ * Real.rpow β (2 / 5))) + 0 * (0 * Real.exp (-c₁ * Real.rpow β (2 / 5))) := by
          ring
      _ ≤ 1 / 4 := hθ.le
  have hs1 : 0 < s := hs0
  have hK1 : 0 ≤ 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) :=
    mul_nonneg (by positivity) (div_nonneg G'.int_pos.le hs1.le)
  have hmag : ((coefficientRgCompensatingJet y).magnitude : ℝ) ≤ Y * coefficientRgMovingScale Cd cd β :=
    (coefficientRgCompensatingJet_magnitude_le y).trans hy
  have hbcold : 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) *
      (6 * P.C.externalMass * (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
        Real.exp (-c₁ * Real.rpow β (2 / 5))) + 7 * t ^ 2 * s *
        ((coefficientRgCompensatingJet y).magnitude : ℝ)) ≤ t ^ 2 / 2 := by
    have h7 : 0 ≤ 7 * t ^ 2 * s := by positivity
    calc _ ≤ 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) *
          (6 * P.C.externalMass * (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
            Real.exp (-c₁ * Real.rpow β (2 / 5))) +
            7 * t ^ 2 * s * (Y * coefficientRgMovingScale Cd cd β)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK1
          have := mul_le_mul_of_nonneg_left hmag h7
          linarith
      _ = 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (6 * P.C.externalMass) *
            (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
              Real.exp (-c₁ * Real.rpow β (2 / 5))) +
          512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (7 * t ^ 2 * s * Y) *
            (Cd * Real.exp (-cd * Real.rpow β (2 / 5))) := by
          unfold coefficientRgMovingScale
          ring
      _ ≤ _ := hb.le
  obtain ⟨W', hW', hWc, hbound⟩ := uvPlaneExit_canonicalCell_coeffMass_le_of_patchGram (ι := ι) D β ξ hβ hξ Q
    hT (H := F.shapeConstant) hH G O D' (P.cut i) E (P.fast i) z (P.K i) hKA hw site loc sites unit
    inputs orders root hroot hs' y g G' hκ hc ht u 0 Wg Bg hGram L (M i) le_rfl hdet hηpos hv hd0 hext
    hrowexp hsite hθ' hbcold hgcold tag A₀ V₀ l₀ j u'
  refine ⟨W', hW', hWc, ?_⟩
  intro m F' V ix pin I
  refine (hbound F' V ix pin I).trans ?_
  -- the number of anchors is polynomial in the scale and absorbed by half of the rate
  set rr : ℝ := (c / 2) * Real.sqrt (1 / (24 * F.shapeConstant)) with hrr
  have hrrpos : 0 < rr := by positivity
  set y₀ : ℝ := Real.sqrt ((T.scale : ℝ) * s) with hy₀
  have hy₀2 : y₀ ^ 2 = (T.scale : ℝ) * s := Real.sq_sqrt (by positivity)
  have hy₀0 : 0 ≤ y₀ := Real.sqrt_nonneg _
  have hcard := uvPlaneRootAnchors_card_le T root inputs hroot
  have hsys := vacuumTreeSystole_le_scale_mul D hT
  have hsys0 := vacuumTreeSystole_nonneg T
  have hscale : (T.scale : ℝ) * D.shapeConstant ≤ (F.shapeConstant / (2 * s)) * y₀ ^ 2 * 2 := by
    rw [hy₀2]
    have : (F.shapeConstant / (2 * s)) * ((T.scale : ℝ) * s) * 2 = (T.scale : ℝ) * F.shapeConstant := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hY : ((uvPlaneRootAnchors root inputs).card : ℝ) ≤
      1 + ((F.shapeConstant / (2 * s)) * y₀ ^ 2 + 3) ^ 2 := by
    refine hcard.trans ?_
    have h3 : vacuumTreeSystole T / 2 + 3 ≤ (F.shapeConstant / (2 * s)) * y₀ ^ 2 + 3 := by
      linarith
    have h4 : 0 ≤ vacuumTreeSystole T / 2 + 3 := by linarith
    have := pow_le_pow_left₀ h4 h3 2
    linarith
  have habs := uvPlane_anchorCount_absorb (c := F.shapeConstant / (2 * s)) (rate := rr) (y := y₀)
    (by positivity) hrrpos hy₀0
  have hΛ : 0 ≤ ∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
      Real.sqrt (firstIntegrationLatticeLength z)) := tsum_nonneg fun _ => Real.exp_nonneg _
  have hKK : 0 ≤ 1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8) := by
    have : 0 < min 1 s := lt_min one_pos hs0
    positivity
  have hexp0 : 0 < Real.exp (-rr * y₀) := Real.exp_pos _
  have hcardexp : ((uvPlaneRootAnchors root inputs).card : ℝ) * Real.exp (-rr * y₀) ≤
      (19 + 48 * (F.shapeConstant / (2 * s)) ^ 2 * (2 / rr) ^ 4) * Real.exp (-(rr / 2) * y₀) :=
    (mul_le_mul_of_nonneg_right hY hexp0.le).trans habs
  have hpre : 0 ≤ W' * (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
      Real.sqrt (firstIntegrationLatticeLength z))) *
      (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8)) *
      (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
        Real.exp (-c₁ * Real.rpow β (2 / 5))) := by positivity
  calc _ = (W' * (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8)) *
          (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
            Real.exp (-c₁ * Real.rpow β (2 / 5)))) *
          (((uvPlaneRootAnchors root inputs).card : ℝ) * Real.exp (-rr * y₀)) := by ring
    _ ≤ (W' * (∑' z : Pt, Real.exp (-((c / 2) * Real.sqrt s) *
          Real.sqrt (firstIntegrationLatticeLength z))) *
          (1179792 * P.C.externalMass / (t ^ 4 * (min 1 s) ^ 8)) *
          (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * (pr / 16))) * C *
            Real.exp (-c₁ * Real.rpow β (2 / 5)))) *
          ((19 + 48 * (F.shapeConstant / (2 * s)) ^ 2 * (2 / rr) ^ 4) *
            Real.exp (-(rr / 2) * y₀)) := mul_le_mul_of_nonneg_left hcardexp hpre
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
