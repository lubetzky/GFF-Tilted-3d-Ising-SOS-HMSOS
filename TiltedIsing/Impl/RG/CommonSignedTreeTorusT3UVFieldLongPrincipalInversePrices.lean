-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPriceLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionSelectedLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionPatchPriceBall
import Mathlib.Tactic

/-! # Selected-line and endpoint patch prices at the actual inverse -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Grassmann Matrix Transfer Weak51
open scoped ENNReal

local notation "Pt" => ℤ × ℤ
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The selected-support line price of the actual finite section covariance. -/
theorem uvPrincipalSectionSelectedLine_inverse_le_of_familyEnvelope
    {T : RGTorusShape} (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (ho : ∀ u, (o u : X[T]) = u)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ P.s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt P.s0.val)
    {ι : Type*} {Cf : FirstStepFamilyConstants} (K : FirstStepFamilyData ι Cf)
    (member : ι) (haExt : a ≤ Cf.externalExponent) (haRow : a ≤ Cf.rowExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (s : Fin d → Pt) (hsInj : Function.Injective s) (loc : HexVertex → Fin d)
    (hs : ∀ q : X[T], ∀ c : Bool,
      s (loc (o q, c)) = torusFirstStepModeCoordinates (o q))
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖P.y‖ < 1) :
    let fast : Matrix (Fin d) (Fin d) ℂ := fun i j =>
      K.covariance.kernel member (s i-s j)
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt Cf.scale : ℂ) *
          K.externalKernel member (s i-v.val)) i j
    let W : Matrix (Fin m) (Fin d) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt Cf.scale : ℂ)⁻¹ *
          K.externalKernel member (v.val-s k)) j i
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let Mc := vacuumPlanarSpatial_windowCompensator P V ix
    let site := fast + B * (C₀ * (1 + Mc.transpose*C₀)⁻¹) * W
    ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' v, vacuumTorusSelectedSupportLine T a
        (physicalT3MatchedSiteCovariance y o loc site) root v) ≤
        ENNReal.ofReal (4 * (Cf.rowMass +
          (Fintype.card JetLeg * (Real.sqrt Cf.scale * Cf.externalMass)) *
          (Fintype.card JetLeg * (Ci / P.s0.val)) *
          (Fintype.card JetLeg * ((Real.sqrt Cf.scale)⁻¹ * Cf.externalMass)) *
          (1 - 6 * Fintype.card JetLeg * Ci * ‖P.y‖)⁻¹)) := by
  intro fast B W C₀ Mc site root
  have hκ₀ : 0 ≤ κ := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by norm_num) ha).trans hκ) (Real.sqrt_pos.mpr P.s0.property)
  have hlim := uvPrincipalSectionJet_tendsto_finiteInverse y o loc fast B C₀ Mc W
    (uvPrincipalSection_inverse_tendsto_of_rate P O H hκ₀ hsmall ix)
  have hd : 0 ≤ (1 - 6 * Fintype.card JetLeg * Ci * ‖P.y‖)⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hsmall).le
  have hcard : 0 ≤ (Fintype.card JetLeg : ℝ) := Nat.cast_nonneg _
  have hsq := Real.sqrt_nonneg Cf.scale
  have hB := mul_nonneg hcard (mul_nonneg hsq Cf.externalMass_pos.le)
  have hC := mul_nonneg hcard (div_nonneg H.line_pos.le P.s0.property.le)
  have hW := mul_nonneg hcard (mul_nonneg (inv_nonneg.mpr hsq) Cf.externalMass_pos.le)
  have hcap := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
    (add_nonneg Cf.rowMass_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hB hC) hW) hd))
  refine uvPrincipalSelectedSupportLine_of_tendsto hcap hlim root ?_
  intro N
  simpa only [one_mul, Matrix.of_apply] using uvPrincipalSectionSelectedLine_le_of_familyEnvelope
    y o ho P O H ha hκ K member haExt haRow ix s hsInj loc hs (1 : ℂ) 1
      zero_le_one (by simp) N (by simpa only [one_mul] using hsmall) root

/-- The original endpoint patch price for the actual finite section covariance. -/
theorem uvPrincipalAllocatedPatchPrice_of_sectionInverse_ball
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) {E : Finset CoefficientRgEdge} {k : ℕ}
    (h : PhysicalTorusOuterHistory J[T,E] (k+1) 1)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q)
    (hadj : ∀ i tag (l l' : Fin (chart (h.1 i) tag).n) (r : Fin 3),
      (chart (h.1 i) tag).selected.white l' =
        (chart (h.1 i) tag).selected.black l + honeycombOffset r →
      o (((chart (h.1 i) tag).selected.white l' : HexCoord) : X[T]) =
        o (((chart (h.1 i) tag).selected.black l : HexCoord) : X[T]) + honeycombOffset r)
    (F : DressedDispersionSourceFastFamily)
    (zF : DressedSourceParameter F.s₀.val F.bStar)
    (hμ : (sourceFastSetup F zF).mu = kasteleynSymbol w)
    (hinside : ∀ v : Fin 2,
      ‖Complex.equivRealProd (F.source.chart.p v)‖ +
        2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val) < Real.pi)
    {ι : Type*} {Cfamily : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι Cfamily) (member : ι)
    (hK : ∀ x, K.covariance.kernel member x =
      dressedSourceFastSpatialMatrixElement F zF x)
    (O : AdaptedInfraredCutoffData)
    {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ
      (sourceFastSetup F zF).s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt (sourceFastSetup F zF).s0.val)
    (haExternal : a ≤ Cfamily.externalExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (s : Fin d → Pt) (loc : HexVertex → Fin d)
    (hs : ∀ q : X[T], ∀ c : Bool,
      s (loc (o q, c)) = torusFirstStepModeCoordinates (o q))
    (α η : ℝ) (hα : 0 < α) (hη : 0 < η)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup F zF).y‖ < 1)
    (scale : ℝ) (hscale : 0 < scale)
    (hleft : 3 * (Fintype.card JetLeg *
      (Real.sqrt Cfamily.scale * Cfamily.externalMass) *
        Real.sqrt (Cg * (sourceFastSetup F zF).s0.val)) * scale ≤
      η/2 - Real.sqrt (16 *
        (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
          (2*Real.pi)^2))
    (hright : (Fintype.card JetLeg *
      ((Real.sqrt Cfamily.scale)⁻¹ * Cfamily.externalMass) *
        (Real.sqrt (Cg * (sourceFastSetup F zF).s0.val) *
          (1-6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup F zF).y‖)⁻¹)) / scale ≤
      η/4 - Real.sqrt (16 *
        (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
          (2*Real.pi)^2)) :
    let Pdisp := sourceFastSetup F zF
    let fast : Matrix (Fin d) (Fin d) ℂ := fun i j =>
      K.covariance.kernel member (s i-s j)
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt Cfamily.scale : ℂ) *
          K.externalKernel member (s i-v.val)) i j
    let W : Matrix (Fin m) (Fin d) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt Cfamily.scale : ℂ)⁻¹ *
          K.externalKernel member (v.val-s k)) j i
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let Mc := vacuumPlanarSpatial_windowCompensator Pdisp V ix
    let site := fast + B * (C₀ * (1 + Mc.transpose*C₀)⁻¹) * W
    let e₀ := Fintype.card JetLeg * (Real.sqrt Cfamily.scale * Cfamily.externalMass) *
      Real.sqrt (Cg * Pdisp.s0.val)
    let e₁ := Fintype.card JetLeg * ((Real.sqrt Cfamily.scale)⁻¹ * Cfamily.externalMass) *
      (Real.sqrt (Cg * Pdisp.s0.val) *
        (1-6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖)⁻¹)
    let Mg := max (Cfamily.ordinaryMass/α + e₀) (Real.sqrt (1+α^2) + e₁)
    uvPrincipalAllocatedPatchPrice (physicalT3MatchedSiteCovariance y o loc site)
      chart w y η (Mg^2) h := by
  intro Pdisp fast B W C₀ Mc site e₀ e₁ Mg
  have hκ₀ : 0 ≤ κ := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by norm_num) ha).trans hκ) (Real.sqrt_pos.mpr Pdisp.s0.property)
  have hlim := uvPrincipalSectionJet_tendsto_finiteInverse y o loc fast B C₀ Mc W
    (uvPrincipalSection_inverse_tendsto_of_rate Pdisp O H hκ₀ hsmall ix)
  refine uvPrincipalAllocatedPatchPrice_of_tendsto hlim chart w y η (Mg^2) h ?_
  intro N
  simpa only [one_mul] using uvPrincipalAllocatedPatchPrice_of_sectionJet_ball D β ξ hT cut h
    chart w y hy₀ hy₁ hy₂ o ho hadj F zF hμ hinside K member hK O H ha hκ haExternal
    ix s loc hs (1 : ℂ) 1 α η zero_le_one hα (by simp) N hη
    (by simpa only [one_mul] using hsmall) scale hscale hleft
    (by simpa only [one_mul] using hright)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
