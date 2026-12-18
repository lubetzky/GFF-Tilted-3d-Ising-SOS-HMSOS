-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSelected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSelected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitOmittedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitBranchSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongSeries
import Mathlib.Tactic

/-! # Common all-order vacuum mass on the full length partition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped Classical

private theorem vacuumBranchBound_mono {A A' L L' c c' x : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hAA' : A ≤ A') (hL : 0 ≤ L) (hLL' : L ≤ L') (hc : c' ≤ c) (hx : 0 ≤ x) :
    A * L^n * Real.exp (-c*x) ≤ A' * (L')^n * Real.exp (-c'*x) :=
  mul_le_mul (mul_le_mul hAA' (pow_le_pow_left₀ hL hLL' _) (pow_nonneg hL _) (hA.trans hAA'))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hx))
    (Real.exp_nonneg _) (mul_nonneg (hA.trans hAA') (pow_nonneg (hL.trans hLL') _))

/-- Sum the regular, exceptional and omitted vacuum rows together on
one small moving chart and one original shell. The exponent and the
prefactors precede temperature, size and unit twist. -/
theorem physicalVacuumTreeSplitCutoff_jointMass_of_supportBound_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {B p lo : ℝ} (hB : 0 < B) (hp : 0 < p) (hlo : 0 < lo)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > 0, ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ A L c : ℝ, 0 < A ∧ 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T),
            N ≤ T.scale → lo ≤ (T.scale : ℝ)*(s.val/2) →
            ∀ (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
              (O : AdaptedInfraredCutoffData) (i : W.weights)
              (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
              (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ i.val / 4),
              K.weights = i.val → cut.cutoff = firstParametersCutoff i.val d hd hangle →
              S.family.source.chart = kasteleynFamilyChart i.val →
              (sourceFastSetup S.family S.member).mu = kasteleynSymbol i.val →
              firstStepFamilyMovingSupportConstant S.family.source ≤ B →
              S.family.s₀ = s → S2PhysicalChart S.family S.member O →
              (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
              firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d →
              d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi →
              6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ →
              G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
              ∀ (r : ℝ), r ≠ 0 →
              ∀ {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E),
                let row (z : Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT word k) :=
                  physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word z.2
                Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤
                  (A*Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2)))) * L^(m+1) := by
  obtain ⟨capS,hcapS,hSF⟩ :=
    physicalVacuumTreeSplit_short_jointMass_of_supportBound_and_externalInputs
      F hexistence hparity W hB hp hlo hpressure
  obtain ⟨capT,hcapT,hTF⟩ :=
    physicalVacuumNativeTorus_long_and_exceptional_of_supportBound_and_externalInputs
      F hexistence hparity hB hlo hp
  obtain ⟨capP,hcapP,hPF⟩ :=
    physicalVacuumTreeSplit_longPlane_jointMass_of_supportBound_and_externalInputs
      F hexistence hparity (fun i : W.weights => i.val) B p hB hp hpressure
  obtain ⟨capO,hcapO,hOF⟩ :=
    physicalVacuumTreeSplit_omitted_jointMass_of_supportBound_and_externalInputs
      F hexistence hparity (fun i : W.weights => i.val) B p hB hp hpressure
  refine ⟨min (min capS capT) (min capP capO),lt_min (lt_min hcapS hcapT) (lt_min hcapP hcapO),?_⟩
  intro C s hs
  obtain ⟨AS,LS,cS,hAS,hLS,hcS,hSF⟩ := hSF C s (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨AT,LT,cT,hAT,hLT,hcT,hTF⟩ := hTF C s (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨LP,bP,cP,hLP,hbP,hcP,hPF⟩ := hPF C s (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨LO,bO,cO,hLO,hbO,hcO,hOF⟩ := hOF C s (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let A := 2*AS + (4*AT + (4*bP + 4*bO))
  let L := max (max LS LT) (max (2*LP) (2*LO))
  let c := min (min cS cT) (min cP cO)
  have hL : 0 < L := hLS.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨A,L,c,by dsimp only [A]; positivity,hL,lt_min (lt_min hcS hcT) (lt_min hcP hcO),?_⟩
  filter_upwards [hSF,hTF,hPF,hOF] with β hSF hTF hPF hOF
  intro D hβ
  obtain ⟨NS,hSF⟩ := hSF hβ
  obtain ⟨NT,hTF⟩ := hTF hβ
  refine ⟨max NS NT,?_⟩
  intro ξ hξ Q T hT G hN hLo cut S O i K d hd hangle hKW hcut hsource hmu hSupport hFs hO hK hscale hinside
    hsep hy₀ hy₁ hy₂ r hr E m word row
  have hwcut : cut.cutoff.weights = K.weights := by rw [hcut,hKW]; rfl
  let x := Real.sqrt ((T.scale : ℝ)*(s.val/2))
  let D₀ := Real.exp (-c*x)
  let bS := AS * L^(m+1) * D₀
  let bT := AT * L^(m+1) * D₀
  let bPlane := (2*bP) * L^(m+1) * D₀
  let bOmit := (4*bO) * L^(m+1) * D₀
  have hsBound := hSF ξ hξ Q hT G ((le_max_left _ _).trans hN) hLo
    cut S O i K d hd hangle hcut hsource hmu hSupport hFs hO hK hscale hinside hsep hy₀ hy₁ hy₂ r hr word
  have htBound := hTF ξ hξ Q hT ((le_max_right _ _).trans hN) G S O i.val d hd hangle K
    (hpressure i) hsource hmu hSupport hFs hO hK hscale hinside cut hcut hsep hLo hy₀ hy₁ hy₂ r hr E m word
  have hpBound := hPF hβ ξ hξ Q hT G cut S O r i K hKW hwcut hsource hSupport hFs hO hK word
  have hoBound := hOF hβ ξ hξ Q hT G cut S O r i K hKW hwcut hsource hSupport hFs hO hK word
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hS := vacuumBranchBound_mono (n := m+1) (L := LS) (L' := L) (c := cS) (c' := c) hAS.le le_rfl hLS.le
    ((le_max_left _ _).trans (le_max_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hT' := vacuumBranchBound_mono (n := m+1) (L := LT) (L' := L) (c := cT) (c' := c) hAT.le le_rfl hLT.le
    ((le_max_right _ _).trans (le_max_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hP := vacuumBranchBound_mono (n := m+1) (L := 2*LP) (L' := L) (c := cP) (c' := c) (show 0 ≤ 2*bP by positivity) le_rfl
    (show 0 ≤ 2*LP by positivity) ((le_max_left _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) hx
  have hOmit := vacuumBranchBound_mono (n := m+1) (L := 2*LO) (L' := L) (c := cO) (c' := c) (show 0 ≤ 4*bO by positivity) le_rfl
    (show 0 ≤ 2*LO by positivity) ((le_max_right _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hx
  have hPX : x ≤ Real.sqrt ((T.scale : ℝ)*s.val) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [s.property])
      (Nat.cast_nonneg _))
  have hPConvert : (2*bP)*(2*LP)^(m+1)*Real.exp (-cP*Real.sqrt ((T.scale : ℝ)*s.val)) ≤ bPlane :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hPX (neg_nonpos.mpr hcP.le)))
      (by positivity)).trans hP
  obtain ⟨hSum,hMass⟩ := physicalVacuumTreeSplitCutoff_jointMass_of_branchMasses
    D β ξ hT G cut S O r word bS bT bPlane bT bOmit
    (fun j => ⟨(hsBound j).1,(hsBound j).2.trans hS⟩)
    (fun j => ⟨(htBound j).1.1,(htBound j).1.2.trans hT'⟩)
    (fun j => ⟨(hpBound j).1,(hpBound j).2.trans hPConvert⟩)
    (fun j => ⟨(htBound j).2.1,(htBound j).2.2.trans hT'⟩)
    ⟨hoBound.1,hoBound.2.trans hOmit⟩
  refine ⟨hSum,hMass.trans_eq ?_⟩
  dsimp only [A,bS,bT,bPlane,bOmit]
  change _ = A * D₀ * L^(m+1)
  dsimp only [A]
  ring

end TiltedIsing.Impl.RG.Packet3

