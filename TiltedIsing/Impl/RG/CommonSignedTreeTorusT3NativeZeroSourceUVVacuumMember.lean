-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVScalar
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
import Mathlib.Tactic

/-! # The native cutoff-zero vacuum and its independent complex bulk scalar -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51

noncomputable section

/-- On the supplied native packet, the ultraviolet vacuum is the
exponential of the original connected site orders and free jet logs.
The independent bulk scalar is fixed before the torus and twist.
The remainder counts the free jet grid error and the interacting
order comparison once each. -/
theorem physicalT3_nativeUVVacuum_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∃ B > 0,
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (δ : ℝ), 0 < δ → ∃ N₀ : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let O := P.O i z
    let setup := sourceFastSetup (P.fast i) z
    let f := physicalVacuumNativeLatticeRow (P.fast i) z O 0
    let bulk := physicalT3NativeUVPlanarOrder D β ξ i.val f
    let Δuv := physicalT3NativeUVJetDensity O setup + ∑' k, bulk k
    ∀ {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
    rgTorusShapeNorm T ≤ H →
    ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z → ∀ r : ℝ, r ≠ 0 →
    let order := physicalTorusUVSiteLogOrder D β ξ hT G frame O (P.cut i) r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
    let diff k := ‖order k - (rgTorusVolume T : ℂ) * bulk k‖
    let uv := (∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) + ∑' k, order k
    let UV := physicalTorusCompensatedUVPolynomial D β ξ hT G frame O (P.cut i) r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    Summable (fun k => ‖bulk k‖) ∧ Summable diff ∧ (∑' k, diff k) ≤ δ ∧
      grassmannScalarPart G.modes UV = Complex.exp uv ∧
      ‖uv - (rgTorusVolume T : ℂ) * Δuv‖ ≤ B * δ := by
  obtain ⟨p,hp,hPressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨c₀,hc₀,hOrder⟩ := physicalT3_nativeUVOrderComparison_on_member F hexistence hparity W
    hSupport hH hlo hp
  obtain ⟨c₁,hc₁,hJet⟩ := physicalT3_nativeUVJetGridError_uniform_on_member support H hSupport hH
  refine ⟨min c₀ c₁,lt_min hc₀ hc₁,?_⟩
  intro s b P hs
  obtain ⟨B,hB,hJet⟩ := hJet W s b P (hs.trans (min_le_right ..))
  refine ⟨B+1, by positivity, ?_⟩
  filter_upwards [hOrder P (hs.trans (min_le_left ..)) (fun i => hPressure i.val i.property)]
    with β hOrder
  intro D hβ δ hδ
  obtain ⟨N₀,hOrder⟩ := hOrder hβ δ hδ
  let guard := max (lo / (s.val / 2)) (max (2 * H + 1) δ⁻¹)
  obtain ⟨n,hn⟩ := exists_nat_ge guard
  refine ⟨max N₀ n, ?_⟩
  intro ξ hξ Q i z O setup f bulk Δuv T hT hN hShape G hy frame hf hz r hr
    order diff uv UV
  have hGuard : guard ≤ (T.scale : ℝ) :=
    hn.trans (by exact_mod_cast (le_max_right N₀ n).trans hN)
  have hScale : lo ≤ (T.scale : ℝ) * (s.val / 2) :=
    (div_le_iff₀ (half_pos s.property)).mp ((le_max_left ..).trans hGuard)
  have hSize : 2 * H < (T.scale : ℝ) :=
    (lt_add_one _).trans_le ((le_max_left ..).trans ((le_max_right ..).trans hGuard))
  have hMesh : (T.scale : ℝ)⁻¹ ≤ δ :=
    (inv_le_comm₀ (by positivity) hδ).mpr ((le_max_right ..).trans ((le_max_right ..).trans hGuard))
  obtain ⟨hBulk,hDiff,hBound⟩ :=
    hOrder ξ hξ Q hT ((le_max_left _ _).trans hN) hShape hScale hSize i z G hy frame hf hz r hr
  have hSetup : sourceFastSetup frame.family frame.member = setup := by
    cases frame with
    | mk family member discarded n J q scale hScale' =>
      change family = P.fast i at hf
      subst family
      change member = z at hz
      subst member
      rfl
  obtain ⟨hFactor,hError⟩ := hJet i z hShape hSize G frame hSetup
  obtain ⟨_,hEq,hRem⟩ := physicalT3_nativeUVVacuum_of_orderComparison D β ξ hT G frame O
    (P.cut i) r bulk (physicalT3NativeUVJetDensity O setup) (B / (T.scale : ℝ)) δ
    hFactor hError hBulk hDiff hBound
  refine ⟨hBulk,hDiff,hBound,hEq,hRem.trans ?_⟩
  rw [add_mul, one_mul, div_eq_mul_inv]
  exact add_le_add (mul_le_mul_of_nonneg_left hMesh hB.le) le_rfl

end

end TiltedIsing.Impl.RG.Packet3
