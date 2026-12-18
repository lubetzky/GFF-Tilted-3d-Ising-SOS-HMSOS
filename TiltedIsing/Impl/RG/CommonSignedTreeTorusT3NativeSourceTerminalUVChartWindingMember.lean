-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLongMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSizeSupport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlaneLongMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularRawTails
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartExceptionalRestart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRestartDisc
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51 Filter
open scoped Classical Topology

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvWinding_discRadius_bounds (n : ℕ) {C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hCap : a⁻¹ ≤ C) :
    let r := 1 / (2 * ((n : ℝ) + 1) * C)
    0 < r ∧ (n : ℝ) * r * C ≤ 1/2 ∧ r ≤ a / (2 * ((n : ℝ) + 1)) := by
  intro r
  have hd : 0 < 2 * ((n : ℝ) + 1) :=
    mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  have hden := mul_pos hd hC
  refine ⟨div_pos one_pos hden, ?_, ?_⟩
  · dsimp only [r]
    calc
      _ = ((n : ℝ) * C) / (2*((n : ℝ)+1)*C) := by ring
      _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith only [hC.le])
  · calc
      r = C⁻¹ / (2*((n : ℝ)+1)) := by
        dsimp only [r]
        rw [← one_div, div_div, mul_comm C]
      _ ≤ _ := div_le_div_of_nonneg_right ((inv_le_comm₀ hC ha).mpr hCap) hd.le

/-- The same member supplies the absolute UV seed budgets and
the alternating winding estimate on a common support-indexed disc. -/
theorem physicalT3_uvSmoothAlternatingChartSeed_sub_bare_of_memberCaps
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo extBound ρ : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax c C B : ℝ, 0 < κMax ∧ 0 < c ∧ 0 < C ∧ 0 < B ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 → G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (o : X[T] → HexCoord), (∀ q, (o q : X[T]) = q) →
        ∀ {κ : ℝ} (hκ : 0 ≤ κ), κ ≤ κMax →
        ∀ E : Finset CoefficientRgEdge,
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let cut := P.cut i
          physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O cut r o E
            κ ρ s.val c C B hκ hρ s.property := by
  obtain ⟨capS,hcapS,short⟩ :=
    physicalT3_uvSmoothChart_shortNorm_le_of_memberCaps F W hexistence hparity hSupport hH hlo hExt hρ
  obtain ⟨capL,hcapL,long⟩ :=
    physicalT3_uvSmoothChart_longNorm_le_of_memberCaps F W hexistence hparity hSupport hH hlo hExt hρ
  obtain ⟨capP,hcapP,plane⟩ :=
    physicalFieldBarePlanarSmoothChart_lengthMass_of_memberCaps F W hexistence hparity hSupport hExt hρ
  obtain ⟨cE,hcE,capE,hcapE,exceptional⟩ :=
    physicalT3_uvSmoothChart_exceptional_wordwise_of_restartWeight F W hexistence hparity
      hSupport hH hlo hExt hρ
  obtain ⟨capT,hcapT,torus⟩ :=
    physicalT3_uvSmoothChartRow_disc_of_restartWeight F W hexistence hparity hSupport hH hlo hExt hρ
  refine ⟨min 1 (min capS (min capL (min capP (min capE capT)))),
    lt_min one_pos (lt_min hcapS (lt_min hcapL (lt_min hcapP (lt_min hcapE hcapT)))), ?_⟩
  intro s b P hCap hExtP
  have hs := s.property
  have hs₁ := hCap.trans (min_le_left _ _)
  have h1 := hCap.trans (min_le_right _ _)
  have h2 := h1.trans (min_le_right _ _)
  have h3 := h2.trans (min_le_right _ _)
  have h4 := h3.trans (min_le_right _ _)
  obtain ⟨κS,aS,δS,cS,hκS,haS,_,hδS,hcS,short⟩ :=
    short P (h1.trans (min_le_left _ _)) hExtP
  obtain ⟨κL,aL,δL,cL,hκL,haL,_,hδL,hcL,long⟩ :=
    long P (h2.trans (min_le_left _ _)) hExtP
  obtain ⟨κP,σ,τ,CP,BP,hκP,hσ,hτ,hCP,hBP,plane⟩ :=
    plane P (h3.trans (min_le_left _ _)) hExtP
  obtain ⟨κE,aE,δE,hκE,haE,_,hδE,exceptional⟩ :=
    exceptional P (h4.trans (min_le_left _ _)) hExtP
  obtain ⟨κT,aT,δT,hκT,haT,_,hδT,torus⟩ :=
    torus P (h4.trans (min_le_right _ _)) hExtP
  obtain ⟨cO,hcO,hOmitRate⟩ := physicalT3_uvPlanarOmitted_rate_le_of_family F hσ
  let H₀ := max 1 F.shapeConstant
  have hH₀ : 0 < H₀ := zero_lt_one.trans_le (le_max_left _ _)
  let cP := min (τ * Real.sqrt (1/(48*H₀))) (σ/(96*H₀))
  have hcP : 0 < cP := lt_min (by positivity) (by positivity)
  let c := min cS (min cL (min cP (min cE cO)))
  let κMax := min κS (min κL (min κP (min κE κT)))
  let C := max aS⁻¹ (max aL⁻¹ (max CP (max aE⁻¹ aT⁻¹)))
  let BS := 12*δS/s.val^2
  let BL := 12*δL/s.val^2
  let BE := 12*δE/s.val^2
  let BT := 12*δT/s.val^2
  let B := 2*(BE + BP + (BS + BL + BP)) + BT
  have hC : 0 < C := (inv_pos.mpr haS).trans_le (le_max_left _ _)
  have hBS : 0 ≤ BS := by positivity
  have hBL : 0 ≤ BL := by positivity
  have hBE : 0 ≤ BE := by positivity
  have hBT : 0 < BT := by positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc : 0 < c := lt_min hcS (lt_min hcL (lt_min hcP (lt_min hcE hcO)))
  refine ⟨κMax,c,C,B,lt_min hκS (lt_min hκL (lt_min hκP (lt_min hκE hκT))), hc,hC,hB,?_⟩
  refine (short.and (long.and (plane.and (exceptional.and torus)))).mono ?_
  intro β hβs D hβ
  obtain ⟨Nₛ,short⟩ := hβs.1 hβ
  obtain ⟨Nₗ,long⟩ := hβs.2.1 hβ
  obtain ⟨Nₑ,exceptional⟩ := hβs.2.2.2.1 hβ
  obtain ⟨Nₜ,torus⟩ := hβs.2.2.2.2 hβ
  refine ⟨max Nₛ (max Nₗ (max Nₑ Nₜ)),?_⟩
  intro ξ hξ Q T hT hN hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho κ hκ hκMax E
  intro z O cut
  unfold physicalT3_uvSmoothAlternatingWindingAt
  intro Γ src I J torusRow planeRow lift price R carry restart
  have hκS' := hκMax.trans (min_le_left _ _)
  have hκL' := hκMax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκP' := hκMax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκE' := hκMax.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hκT' := hκMax.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hNS := (le_max_left Nₛ _).trans hN
  have hNL := (le_max_left Nₗ _).trans ((le_max_right Nₛ _).trans hN)
  have hNE := (le_max_left Nₑ Nₜ).trans ((le_max_right Nₗ _).trans ((le_max_right Nₛ _).trans hN))
  have hNT := (le_max_right Nₑ Nₜ).trans ((le_max_right Nₗ _).trans ((le_max_right Nₛ _).trans hN))
  have hH' : D.shapeConstant ≤ H₀ := (F.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have hCT : aT⁻¹ ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCP' : CP ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hR,hRadius,hRtorus⟩ := uvWinding_discRadius_bounds E.card hC haT hCT
  let Fp := Real.exp (κ * Real.sqrt (s.val * planarTupleDiameter lift))
  let Fq := Real.exp (κ * Real.sqrt (s.val * quotientTupleDiameter Γ src))
  have hFq : 0 ≤ Fq := Real.exp_nonneg _
  have hFp : 0 ≤ Fp := Real.exp_nonneg _
  have hDiameter : quotientTupleDiameter Γ src = quotientTupleDiameter Γ
      (fun e : E => torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) := by
    simp only [quotientTupleDiameter_eq_diam]
    congr 1
    exact (Fintype.equivFin E).symm.surjective.range_comp _
  have hQDom : Fq ≤ Fp := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [hDiameter]
    exact quotientTupleDiameter_le_lift Γ lift
  have hTDisc := torus ξ hξ Q hT hNT hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho hκ hκT' E
  have hTorus : PhysicalT3RootedSourceBudget R (Fp * BT) torusRow := by
    intro U
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hR.le hRtorus _) (norm_nonneg (torusRow j))).trans (hTDisc U)
  let size {m : ℕ} {w : Fin (m+1) → E} (j : J m w) :=
    ∏ v, Real.exp (σ * (j.2.2.1.val.1 v).edges.card)
  have hSize₀ {m : ℕ} {w : Fin (m+1) → E} (j : J m w) : 0 ≤ size j :=
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hSize₁ {m : ℕ} {w : Fin (m+1) → E} (j : J m w) : 1 ≤ size j := by
    dsimp only [size]
    rw [← Real.exp_sum]
    exact Real.one_le_exp (Finset.sum_nonneg fun _ _ => mul_nonneg hσ.le (Nat.cast_nonneg _))
  have hLength (m : ℕ) (w : Fin (m+1) → E) :
      physicalFieldBarePlanarSmoothLengthBound D β ξ cut.cutoff.weights G S O (Subtype.val ∘ w)
        κ ρ s.val σ τ hρ hs (BP * CP^(m+1)) :=
    hβs.2.2.1 hβ ξ hξ Q G i S hS hκ hκP' (Subtype.val ∘ w)
  have hPlaneSize (m : ℕ) (w : Fin (m+1) → E) :
      Summable (fun j : J m w => size j * ‖planeRow ⟨m,w,j⟩‖) ∧
        (∑' j : J m w, size j * ‖planeRow ⟨m,w,j⟩‖) ≤ (Fp * BP) * C^(m+1) := by
    have hm := hLength m w
    unfold physicalFieldBarePlanarSmoothLengthBound at hm
    have hSize := physicalFieldBarePlanarSmoothChart_sizeNorm_le_of_lengthMass
      D β ξ cut.cutoff.weights G S O w hκ hρ hs hτ.le hm.1 hm.2
    exact ⟨hSize.1, hSize.2.trans (by
      rw [mul_assoc]
      exact mul_le_mul hQDom (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hCP.le hCP' _) hBP.le) (by positivity) hFp)⟩
  have hPlaneWord (m : ℕ) (w : Fin (m+1) → E) (U : Finset (J m w)) :
      (∑ j ∈ U, ‖planeRow ⟨m,w,j⟩‖) ≤ (Fp * BP) * C^(m+1) := by
    have h := hPlaneSize m w
    refine (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _) (hSize₁ j)).trans ?_
    exact (h.1.sum_le_tsum U (fun j _ => mul_nonneg (hSize₀ j) (norm_nonneg _))).trans h.2
  have hPlane := physicalT3_rootedSourceBudget_of_wordwise hR.le (mul_nonneg hFp hBP.le)
    hC.le hRadius planeRow hPlaneWord
  have hPgeom : 0 ≤ Real.sqrt ((T.scale : ℝ) * s.val) := Real.sqrt_nonneg _
  let gain := Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s.val))
  have hGain (r : ℝ) (hr : c ≤ r) : Real.exp (-r * Real.sqrt ((T.scale : ℝ)*s.val)) ≤ gain := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) hPgeom
  have hcS' : c ≤ cS := min_le_left _ _
  have hcL' : c ≤ cL := (min_le_right _ _).trans (min_le_left _ _)
  have hcP' : c ≤ cP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcE' : c ≤ cE := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcO' : c ≤ cO := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCshort : aS⁻¹ ≤ C := le_max_left _ _
  have hClong : aL⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCexc : aE⁻¹ ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hRate : c * Real.sqrt ((T.scale : ℝ)*s.val) ≤
      σ * min D.cstar (18*D.shapeConstant)⁻¹ * (T.scale : ℝ) :=
    (mul_le_mul_of_nonneg_right hcO' hPgeom).trans (hOmitRate hβ T hs.le hs₁)
  have hRegPrice : 0 ≤ BS + BL + BP := by positivity
  have hTPrice : Fp * BT ≤ price := by
    have h : BT ≤ B := by dsimp only [B]; linarith
    change Fp * _ ≤ B * Fp
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left h hFp
  have hPPrice : Fp * BP ≤ price := by
    have h : BP ≤ B := by dsimp only [B]; linarith
    change Fp * _ ≤ B * Fp
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left h hFp
  refine ⟨fun U => (hTorus U).trans hTPrice, fun U => (hPlane U).trans hPPrice, ?_⟩
  intro A hA
  have hW : 2 * ((Fp * BE) + (Fp * BP) + Fp * (BS + BL + BP)) ≤ price := by
    calc
      _ = Fp * (2*(BE + BP + (BS + BL + BP))) := by ring
      _ ≤ price := by
        change _ ≤ B * Fp
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBT.le) hFp
  refine (physicalT3_uvSmoothAlternatingChartSeed_sub_bare_of_regularWordSums D β ξ hT G S O cut r o
    (R := R) (BT := Fp*BT) (BP := Fp*BP) (σ := σ) (Bₑ := Fp*BE) (Bₚ := Fp*BP) (Bᵣ := Fp * (BS + BL + BP)) (C := C)
    hκ hρ hs hc.le hR (mul_nonneg hFp hBE)
    (mul_nonneg hFp hBP.le) (mul_nonneg hFp hRegPrice) hC.le hσ.le hRadius hRate hA
    hTorus hPlane ?_ hPlaneSize ?_).trans
      (mul_le_mul_of_nonneg_right hW (Real.exp_nonneg _))
  · intro m w U
    have h := exceptional ξ hξ Q hT hNE hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho hκ hκE' w U
    refine h.trans ?_
    have hPow := pow_le_pow_left₀ (inv_nonneg.mpr haE.le) hCexc (m+1)
    calc
      _ ≤ gain * ((Fp * BE) * C^(m+1)) :=
        mul_le_mul (hGain cE hcE') (mul_le_mul_of_nonneg_left hPow (mul_nonneg hFp hBE))
          (by positivity) (Real.exp_nonneg _)
      _ = _ := by ring
  · intro m w
    let TI := {j : I m w // VacuumRegularInputs D j.2.2.1.val}
    have ht : Summable (fun j : TI => ‖torusRow ⟨m,w,j.val⟩‖) := by
      apply summable_of_sum_le (c := Fp * BT / R^(m+1)) (fun _ => norm_nonneg _)
      intro U
      apply (le_div_iff₀ (pow_pos hR _)).mpr
      rw [mul_comm, Finset.mul_sum]
      let incl : TI ↪ PhysicalT3RootedSourceIndex E I :=
        ⟨fun j => ⟨m,w,j.val⟩, fun j k h => Subtype.val_injective
          (by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h)⟩
      have hU := hTorus (U.map incl)
      rw [Finset.sum_map] at hU
      exact hU
    have hp : Summable (fun j : J m w => ‖planeRow ⟨m,w,j⟩‖) :=
      (hPlaneSize m w).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
        le_mul_of_one_le_left (norm_nonneg _) (hSize₁ j)
    have hLen := hLength m w
    unfold physicalFieldBarePlanarSmoothLengthBound at hLen
    have hPlaneLong := physicalFieldBarePlanarSmoothChart_longSizeNorm_le_of_lengthMass
      D β ξ cut.cutoff.weights hT G S O w hκ hρ hs hs₁ hH' hσ.le hτ.le hLen.1 hLen.2
    have hLong := long ξ hξ Q hT hNL hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho hκ hκL' w
    let Fw := Real.exp (κ * Real.sqrt (s.val * quotientTupleDiameter Γ
      (fun e : E => torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1)))
    have hFw : Fw = Fq := by
      dsimp only [Fw, Fq]
      rw [hDiameter]
    have hShort := short ξ hξ Q hT hNS hShape hSize G i S hS r hr hy₀ hy₁ hy₂ o ho hκ hκS' w
    have hCompare := physicalT3_uvSmoothAlternating_regular_sub_le_of_unprojectedTails
      D β ξ hT G S O cut r o w hρ hs hH' ht hp hShort hLong.2 hPlaneLong.2
    have hPrice {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ C) (hr : c ≤ r) :
        Fq * a^(m+1) * (b * Real.exp (-r * Real.sqrt ((T.scale : ℝ)*s.val))) ≤
          Fp * b * gain * C^(m+1) := by
      have hp := pow_le_pow_left₀ ha hac (m+1)
      calc
        _ ≤ (Fp * C^(m+1)) * (b * gain) :=
          mul_le_mul (mul_le_mul hQDom hp (pow_nonneg ha _) hFp)
            (mul_le_mul_of_nonneg_left (hGain r hr) hb)
            (by positivity) (by positivity)
        _ = _ := by ring
    refine hCompare.trans ?_
    change Fw * (aS⁻¹)^(m+1) * (12*δS*Real.exp (-cS*Real.sqrt ((T.scale : ℝ)*s.val))/s.val^2) +
      Fw * (aL⁻¹)^(m+1) * (12*δL*Real.exp (-cL*Real.sqrt ((T.scale : ℝ)*s.val))/s.val^2) +
      Fq * Real.exp (-cP*Real.sqrt ((T.scale : ℝ)*s.val)) * (BP * CP^(m+1)) ≤ _
    rw [hFw]
    calc
      _ = (Fq * (aS⁻¹)^(m+1) * (BS * Real.exp (-cS * Real.sqrt ((T.scale : ℝ)*s.val)))) +
          (Fq * (aL⁻¹)^(m+1) * (BL * Real.exp (-cL * Real.sqrt ((T.scale : ℝ)*s.val)))) +
          (Fq * CP^(m+1) * (BP * Real.exp (-cP * Real.sqrt ((T.scale : ℝ)*s.val)))) := by
            dsimp only [BS, BL]
            ring
      _ ≤ _ := (add_le_add (add_le_add
        (hPrice (inv_nonneg.mpr haS.le) hBS hCshort hcS')
        (hPrice (inv_nonneg.mpr haL.le) hBL hClong hcL'))
        (hPrice hCP.le hBP.le hCP' hcP')).trans_eq (by ring)

end TiltedIsing.Impl.RG.Packet3
