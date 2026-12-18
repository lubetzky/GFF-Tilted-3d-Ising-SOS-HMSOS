-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartSmall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSiteRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalMemberCap
import Mathlib.Tactic

/-! # The chart mass of the readback rows on a member, in the consumer's rate

`uvPlaneRows_chartMass_le_rate_on_member`: on a member `P` of a temperature-indexed family,
with the constants `p, κ, c, η, t, ρ` fixed (they satisfy the conditions `hrad`, `hext`, `hrowexp`, `hr`,
`hgR`), there are constants `u, L, M, C, c₁` (before the temperature) such that, for every `Cd > 0`,
`0 < cd ≤ c₁`, `Y ≥ 0`, and for all large `β`, every window datum of the exit bridge and every finite set `I`
of chart indices gives the bound `C' δ exp(-rate √(T.scale s))` with `δ = coefficientRgMovingScale Cd cd β`,
under the premise `‖y‖ ≤ Y δ`. The rooted activity budget is the rate
`E₀ C exp(-c₁ β^(2/5))` of `uvPlaneExit_hsite_rate_on_member` and is at most `(E₀ C/Cd) δ`
(`uvPlaneExit_rate_le_movingScale`). `uvPlane_G_of_outerCorrection` provides the merger row bounds `G`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 Filter Dimers
open scoped ENNReal Topology

attribute [local instance] nativeUVPlanarOuterImagesOrder

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- **Item (3): the merger row bounds `G` of the shell pairing of the correction symbol on a member.** -/
theorem uvPlane_G_of_outerCorrection (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κ₁ Ci Cg Cp : ℝ, 0 < cap ∧ 0 < κ₁ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (κ c : ℝ), 0 ≤ κ → 0 ≤ c →
      κ + 2 * c ≤ κ₁ →
      Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing
        (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) s.val)
        (κ + 2 * c) s.val Ci Cg Cp) := by
  obtain ⟨cap, κ₁, Ci, Cg, Cp, hcap, hκ₁, hCi, hCg, hCp, h⟩ :=
    uvPlaneExit_outerCorrection_rowBounds support hsupport
  exact ⟨cap, κ₁, Ci, Cg, Cp, hcap, hκ₁, hCi, hCg, hCp, fun P hs i y κ c hκ hc hκc =>
    h P hs i y (κ + 2 * c) (by linarith) hκc⟩

/-- Real arithmetic of the cold smallness `hb`: if the activity budget `d ≤ d₀ δ`, the compensator
magnitude is at most `Y δ` and `δ` is at most `t² / (2 (K₁ + 1))`, then `hb` holds in real form. -/
theorem uvPlane_hbR_aux {nc Ci s Mx d d₀ δ t mag Y : ℝ} (hnc : 0 ≤ nc) (hCi : 0 ≤ Ci) (hs : 0 < s)
    (hMx : 0 ≤ Mx) (ht : 0 < t) (hY : 0 ≤ Y) (hd₀ : 0 ≤ d₀) (hδ : 0 ≤ δ) (hmag0 : 0 ≤ mag)
    (hdd : d ≤ d₀ * δ) (hmag : mag ≤ Y * δ)
    (hδε : δ ≤ t ^ 2 / (2 * (1024 * nc * (Ci / s) * (6 * Mx * d₀ + 7 * t ^ 2 * s * Y) + 1))) :
    1024 * nc * (Ci / s) * (6 * Mx * d + 7 * t ^ 2 * s * mag) ≤ t ^ 2 / 2 := by
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 1024 * nc * (Ci / s) * (6 * Mx * d₀ + 7 * t ^ 2 * s * Y) :=
    ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  rw [← hK₁] at hδε
  have h0 : 6 * Mx * d + 7 * t ^ 2 * s * mag ≤ (6 * Mx * d₀ + 7 * t ^ 2 * s * Y) * δ := by
    have h1 : 6 * Mx * d ≤ 6 * Mx * (d₀ * δ) := mul_le_mul_of_nonneg_left hdd (by positivity)
    have h2 : 7 * t ^ 2 * s * mag ≤ 7 * t ^ 2 * s * (Y * δ) :=
      mul_le_mul_of_nonneg_left hmag (by positivity)
    calc _ ≤ 6 * Mx * (d₀ * δ) + 7 * t ^ 2 * s * (Y * δ) := add_le_add h1 h2
      _ = _ := by ring
  have h1 : 1024 * nc * (Ci / s) * (6 * Mx * d + 7 * t ^ 2 * s * mag) ≤ K₁ * δ := by
    calc _ ≤ 1024 * nc * (Ci / s) * ((6 * Mx * d₀ + 7 * t ^ 2 * s * Y) * δ) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = K₁ * δ := by rw [hK₁]; ring
  have h2 : K₁ * δ ≤ K₁ * (t ^ 2 / (2 * (K₁ + 1))) := mul_le_mul_of_nonneg_left hδε hK₁0
  have h3 : K₁ * (t ^ 2 / (2 * (K₁ + 1))) ≤ t ^ 2 / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg t, hK₁0]
  linarith

/-- **The chart mass of the readback rows of the exit on a member, in the consumer's rate and
the factor `δ = coefficientRgMovingScale Cd cd β`.** -/
theorem uvPlaneRows_chartMass_le_rate_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) {p : ℝ} (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    {κ c η t ρ Ci Cg Cp : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hη : 0 < η) (ht : 0 < t) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 ≤ Cg)
    (hrad : η + 2 * (((2 * t * max 1 P.C.externalMass) * 2) * Real.exp 1) ≤ p / 8)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.rowExponent)
    (hr : 8 * (ρ * Real.sqrt s.val / t) < 1) (hgR : 2048 * Cg * s.val ≤ t ^ 2)
    (hG : ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing
        (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) s.val)
        (κ + 2 * c) s.val Ci Cg Cp)) :
    ∃ (u : ℝ) (L : ℕ+) (M : W.weights → Dimers.PlaneHoneycombMatching) (C c₁ : ℝ),
    0 < u ∧ 0 < C ∧ 0 < c₁ ∧
    ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ c₁ → 0 ≤ Y →
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
      (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
      (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
      {n d' : ℕ} (loc : HexVertex → Fin n) (x : Fin n → Pt)
      (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
      (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d', firstTreeWindowSite sites d' q = -t)
      (K : ℕ) {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
      (root : HexCoord) (hkeep : ∀ P', UVSectionKeep D T root P' → keep P')
      (ρ₀ : ℝ) (hρ₀0 : 0 ≤ ρ₀)
      (hρ₀ : firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates root) ≤ ρ₀)
      (Gr : CoefficientRgSampledPhysicalGrid T)
      (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K)
      (hy : ‖y.val‖ ≤ Y * coefficientRgMovingScale Cd cd β),
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let D₀ := physicalNativeShellChart (movingNativeChart O)
    let Zs := (vacuumPlanarWindowInputs patch).filter keep
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
    let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs)
    let UZ (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z j) []
    ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κ ρ s.val q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖ ≤
      (Real.exp (c * Real.sqrt (s.val * (1 + ρ₀))) *
          uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass *
            (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s.val / (2 * η)) * C / Cd)) Y) *
        coefficientRgMovingScale Cd cd β *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s.val)) := by
  have hs : 0 < s.val := s.property
  have hMx : 0 < P.C.externalMass := P.C.externalMass_pos
  have hrow : 0 < P.C.rowMass := P.C.rowMass_pos
  obtain ⟨u, L, M, C, c₁, hu, hC, hc₁, hR⟩ := uvPlaneExit_hsite_rate_on_member F hexistence hparity
    P hp hpressure κ s.val c η (2 * t) P.C.externalMass hη (by positivity) hrad
  refine ⟨u, L, M, C, c₁, hu, hC, hc₁, ?_⟩
  intro Cd cd Y hCd hcd hcd1 hY
  set E0 : ℝ := Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s.val / (2 * η)) with hE0
  have hE0pos : 0 < E0 := Real.exp_pos _
  set d₀ : ℝ := E0 * C / Cd with hd₀
  have hd₀pos : 0 < d₀ := by positivity
  set v : ℝ := p / 4 / 16 with hv
  have hvpos : 0 < v := by positivity
  have hθe := uvPlane_eventually_expRate_le (C := E0 * C) (c := c₁)
    (ε := v / (128 * Real.exp 2 * P.C.rowMass)) hc₁ (by positivity)
  have hbe := uvPlane_eventually_expRate_le (C := Cd) (c := cd)
    (ε := t ^ 2 / (2 * (1024 * (Fintype.card JetLeg : ℝ) * (Ci / s.val) *
      (6 * P.C.externalMass * d₀ + 7 * t ^ 2 * s.val * Y) + 1))) hcd (by positivity)
  filter_upwards [hR, eventually_ge_atTop (0 : ℝ), hθe, hbe] with β hR hβ0 hθ' hb'
  intro D hβ ξ hξ Q i y e sites patch keep _ n d' loc x hsite V hV K T hT H hH root hkeep ρ₀ hρ₀0 hρ₀ Gr
    I hI hy
  obtain ⟨Wg, Bg, hGram, hdet, hact⟩ := hR hβ ξ hξ Q i y
  set δ : ℝ := coefficientRgMovingScale Cd cd β with hδdef
  set d : ℝ := E0 * C * Real.exp (-c₁ * Real.rpow β (2 / 5)) with hddef
  have hd : 0 ≤ d := by rw [hddef]; positivity
  have hδ0 : 0 ≤ δ := by rw [hδdef]; unfold coefficientRgMovingScale; positivity
  have hdd : d ≤ d₀ * δ :=
    uvPlaneExit_rate_le_movingScale (Cr := E0 * C) (cr := c₁) (Bmark := Cd) (Cd := Cd) (cd := cd)
      (β := β) (by positivity) hCd le_rfl hcd1 hβ0
  have hθ : 4 * (8 * Real.exp 2 * P.C.rowMass * d / v) ≤ 1 / 4 := by
    have hq : 0 < 128 * Real.exp 2 * P.C.rowMass := by positivity
    have h1 : d ≤ v / (128 * Real.exp 2 * P.C.rowMass) := hθ'
    rw [le_div_iff₀ hq] at h1
    have h2 : 4 * (8 * Real.exp 2 * P.C.rowMass * d / v) = 32 * Real.exp 2 * P.C.rowMass * d / v := by
      ring
    rw [h2, div_le_iff₀ hvpos]
    nlinarith
  have hmag0 : 0 ≤ ((coefficientRgCompensatingJet y.val).magnitude : ℝ) := NNReal.coe_nonneg _
  have hmag : ((coefficientRgCompensatingJet y.val).magnitude : ℝ) ≤ Y * δ :=
    (coefficientRgCompensatingJet_magnitude_le y.val).trans hy
  have hbR := uvPlane_hbR_aux (nc := (Fintype.card JetLeg : ℝ)) (Nat.cast_nonneg _) hCi hs hMx.le ht
    hY hd₀pos.le hδ0 hmag0 hdd hmag hb'
  have hb := uvPlane_hb_of_real ht hs hCi hmag0 (by positivity : 0 ≤ 6 * P.C.externalMass * d) hbR
  have hg := uvPlane_hg_of_real ht hCg hs.le hgR
  exact uvPlaneRows_chartMass_le_rate_of_patchGram (D := D) Q P i y e sites patch keep loc x hsite V hV
    (hG i y).some hκ hc ht u 0 Wg Bg hGram L (M i) le_rfl hdet hη hvpos hd hext hrowexp hact hθ K hT hH
    root hkeep ρ₀ hρ₀0 hρ₀ Gr hρ hr I hI hδ0 hd₀pos.le hY hdd hmag hb hg

end TiltedIsing.Impl.RG.Packet3
