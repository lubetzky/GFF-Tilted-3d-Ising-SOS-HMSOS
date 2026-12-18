-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalAllocatedPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionKernelGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionKernelReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalBareChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalHistoryPatchBall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPatchParameter
import Mathlib.Tactic

/-! # Rowwise principal patch price from the section jet, ball version

The hypothesis `hfix` (the selected sites are fixed by `o`) is replaced by `hadj` (planar neighbours among
the selected sites have planar-neighbour `o`-lifts), which holds for every chart of a pattern whose
vertices lift into the root ball (`uvChart_oLift_adj_of_inBall`). -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped InnerProductSpace

local notation "Pt" => ℤ × ℤ
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The principal section jet pays the original residual determinant and
each labelled endpoint patch on one and the same history. The two
section Gram vectors may be rescaled by `scale`; the η margins then
include the bare stencil and both section contributions. -/
theorem uvPrincipalAllocatedPatchPrice_of_sectionJet_ball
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
    (ζ : ℂ) (R α η : ℝ) (hR : 0 ≤ R) (hα : 0 < α)
    (hζ : ‖ζ‖ ≤ R) (N : ℕ) (hη : 0 < η)
    (hsmall : R * (6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup F zF).y‖) < 1)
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
          (1-R*(6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup F zF).y‖))⁻¹)) / scale ≤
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
    let coeff r : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
      (if r = 0 then fast i j else 0) +
        ∑ u, ∑ f, B i u * (C₀ * (-(Mc.transpose*C₀))^r) u f * W f j
    let Cₚ : Matrix (Fin (Fintype.card X[T]))
        (Fin (Fintype.card X[T])) ℂ := Matrix.of fun i j =>
      (uvCompensatorJet N fun r =>
        physicalT3MatchedSiteCovariance y o loc (coeff r) i j).eval ζ
    let e₀ := Fintype.card JetLeg * (Real.sqrt Cfamily.scale * Cfamily.externalMass) *
      Real.sqrt (Cg * Pdisp.s0.val)
    let e₁ := Fintype.card JetLeg * ((Real.sqrt Cfamily.scale)⁻¹ * Cfamily.externalMass) *
      (Real.sqrt (Cg * Pdisp.s0.val) *
        (1-R*(6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖))⁻¹)
    let Mg := max (Cfamily.ordinaryMass/α + e₀) (Real.sqrt (1+α^2) + e₁)
    uvPrincipalAllocatedPatchPrice Cₚ chart w y η (Mg^2) h := by
  classical
  intro Pdisp fast B W C₀ Mc coeff Cₚ e₀ e₁ Mg
  have hq : 0 ≤ 6 * (Fintype.card JetLeg : ℝ) * Ci * ‖Pdisp.y‖ := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Nat.cast_nonneg _)) H.line_pos.le) (norm_nonneg _)
  have hden : 0 < 1 - R * (6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖) := by
    nlinarith [hsmall]
  have hCmass : 0 ≤ Cfamily.externalMass := Cfamily.externalMass_pos.le
  have hCg : 0 ≤ Cg := H.gram_pos.le
  have he₀ : 0 ≤ e₀ := by dsimp [e₀]; positivity
  have he₁ : 0 ≤ e₁ := by dsimp [e₁]; positivity
  let patch (tag : Fin (k+1) → Bool) (v : Fin (k+1)) :=
    (chart (h.1 v) (tag v)).selected
  let patchT (tag : Fin (k+1) → Bool) (v : Fin (k+1)) :=
    torusEntropyPatches_quotientPatchSupport T
      (chart (h.1 v) (tag v)).a (chart (h.1 v) (tag v)).b
      (torusFirstTreesInputPattern (h.1 v)) (patch tag v)
      (chart (h.1 v) (tag v)).black_range (chart (h.1 v) (tag v)).white_range
  let n (tag : Fin (k+1) → Bool) (v : Fin (k+1)) :=
    (chart (h.1 v) (tag v)).n
  let t (tag : Fin (k+1) → Bool) (v : Fin (k+1)) :=
    (chart (h.1 v) (tag v)).t
  let Z (tag : Fin (k+1) → Bool) := Σ v, Fin (n tag v)
  let e (tag : Fin (k+1) → Bool) : Fin (Fintype.card (Z tag)) ≃ Z tag :=
    (Fintype.equivFin (Z tag)).symm
  let x (tag : Fin (k+1) → Bool) (i : Fin (Fintype.card (Z tag))) :=
    (patch tag (e tag i).1).white (e tag i).2
  let z (tag : Fin (k+1) → Bool) (i : Fin (Fintype.card (Z tag))) :=
    (patch tag (e tag i).1).black (e tag i).2
  let bare (x z : HexCoord) :=
    torusFirstTreesWhiteSiteGauge y x *
      dressedSourceFastSpatialMatrixElement F zF
        (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z) *
      torusFirstTreesBlackSiteGauge y z
  let fastF : Matrix (Fin d) (Fin d) ℂ := fun i j =>
    dressedSourceFastSpatialMatrixElement F zF (s i-s j)
  let jet : Matrix (Fin m) (Fin m) ℂ :=
    ∑ r ∈ Finset.range (N+1), ζ^r • (-(Mc.transpose*C₀))^r
  let correction : Matrix (Fin d) (Fin d) ℂ := B * (C₀ * jet) * W
  let bareSite : Matrix (Fin (Fintype.card X[T]))
      (Fin (Fintype.card X[T])) ℂ := fun i j =>
    let u := o (rgBerezinCoordinateIndex T i)
    let v := o (rgBerezinCoordinateIndex T j)
    torusFirstTreesWhiteSiteGauge y u *
      dressedSourceFastSpatialMatrixElement F zF
        (torusFirstStepModeCoordinates u - torusFirstStepModeCoordinates v) *
      torusFirstTreesBlackSiteGauge y v
  have hfast : fast = fastF := by
    ext i j
    exact hK (s i-s j)
  have hwhite (q : X[T]) :
      s (loc (whiteVertex (o q))) = torusFirstStepModeCoordinates (o q) := by
    simpa only [whiteVertex] using hs q false
  have hblack (q : X[T]) :
      s (loc (blackVertex (o q))) = torusFirstStepModeCoordinates (o q) := by
    simpa only [blackVertex] using hs q true
  have hsplit := uvPrincipalMatchedSiteCovariance_addFast_eq y o loc s
    (dressedSourceFastSpatialMatrixElement F zF) (by
      intro q c
      exact hs q c) correction
  have hjetEval := uvPrincipalSectionJet_eval_eq_finiteKernel y o loc fast B C₀ Mc W N ζ
  have hCeq : Cₚ = physicalT3MatchedSiteCovariance y o loc
      (fast + correction) := by
    ext i j
    simpa only [Cₚ, coeff, B, W, C₀, Mc, fast, correction, Pdisp, Matrix.of_apply]
      using hjetEval i j
  have hCfast : Cₚ = bareSite +
      physicalT3MatchedSiteCovariance y o loc correction := by
    rw [hCeq, hfast]
    simpa only [bareSite] using hsplit
  obtain ⟨U₀,W₀,hU₀,hW₀,hbase⟩ :=
    uvPrincipalBareStencil_gram_of_supportRadius F zF w hμ y hy₀ hy₁ hy₂ hinside
  intro tag
  let pairs := Fintype.card (Z tag)
  let x' := x tag
  let z' := z tag
  let e' := e tag
  let patchT' := patchT tag
  let p := h.1
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords p))
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let bs := Prod.fst ∘ firstTreeInputSlotLabel (physicalTorusOuterWords p) ∘
    firstTreeRoleBlackSlot role h.2.1.property
  let ws := Prod.fst ∘ firstTreeInputSlotLabel (physicalTorusOuterWords p) ∘
    firstTreeRoleWhiteSlot role h.2.1.property
  let tree := h.2.2.1.val
  let hist := h.2.2.2.1.val
  let J' : Matrix (Fin pairs) (Fin pairs) ℂ :=
    (physicalT3MatchedSiteCovariance y o loc correction).submatrix
      (fun i => (rgBerezinCoordinateIndex T).symm (x' i : X[T]))
      (fun j => (rgBerezinCoordinateIndex T).symm (z' j : X[T]))
  let P' : Matrix (Fin pairs) (Fin pairs) ℂ := Matrix.of (fun i j =>
    bare (o ((x' i : HexCoord) : X[T])) (o ((z' j : HexCoord) : X[T]))) + J'
  let Bpatch := vacuumFirstChangeLeftPatch patchT' e' w y
  let Kdet := ∏ v, ‖((chart (p v) (tag v)).patchMatrix w y).det‖
  let missing := ∑ v, Fintype.card (patch tag v).Residual
  let deleted := pairs - firstTreeRoleCount role .fastBlack + tree.toList.length
  letI normedGroup : NormedAddCommGroup H.gramSpace := H.normedGroup
  letI innerSpace : InnerProductSpace ℂ H.gramSpace := H.innerSpace
  have hGram := uvPrincipalFamilySectionJet_fullKernelGram_of_externalExponent
      Pdisp O H ha hκ K member haExternal ix s patchT' e' w y
      (by
        intro j
        fin_cases j <;> simp [hy₀, hy₁, hy₂]) o loc hwhite hblack hR hα ζ hζ N hsmall
  obtain ⟨Fg,Gg,U',W',hFG,hFbound,hGbound,hJgram,hU'bound,hW'bound⟩ := hGram
  let U₁ : Fin pairs → H.gramSpace := fun i => (scale : ℂ) • U' i
  let W₁ : Fin pairs → H.gramSpace := fun i => ((scale : ℂ)⁻¹) • W' i
  have hU₁ : ∀ i, ‖U₁ i‖ ≤ 3*e₀*scale := by
    intro i
    have hnorm : ‖(scale : ℂ)‖ = scale := by
      rw [Complex.norm_real, Real.norm_of_nonneg hscale.le]
    calc
      ‖U₁ i‖ = ‖(scale : ℂ)‖ * ‖U' i‖ := by
        change ‖(scale : ℂ) • U' i‖ = _
        rw [norm_smul]
      _ = scale * ‖U' i‖ := by rw [hnorm]
      _ ≤ scale * (3*e₀) :=
        mul_le_mul_of_nonneg_left (by change ‖U' i‖ ≤ 3*e₀; exact hU'bound i) hscale.le
      _ = 3*e₀*scale := by ring
  have hW₁ : ∀ i, ‖W₁ i‖ ≤ e₁/scale := by
    intro i
    have hnorm : ‖(scale : ℂ)⁻¹‖ = scale⁻¹ := by
      simp [Complex.norm_real, Real.norm_of_nonneg hscale.le]
    rw [show W₁ i = ((scale : ℂ)⁻¹) • W' i by rfl, norm_smul, hnorm]
    calc
      scale⁻¹ * ‖W' i‖ ≤ scale⁻¹ * e₁ :=
        mul_le_mul_of_nonneg_left (by simpa only [e₁] using hW'bound i)
          (inv_nonneg.mpr hscale.le)
      _ = e₁/scale := by rw [div_eq_mul_inv, mul_comm]
  have hJgram' : ∀ i j, (Bpatch * J') i j = ⟪U₁ i,W₁ j⟫_ℂ := by
    intro i j
    have h := hJgram i j
    have hsc : ((scale : ℂ)⁻¹) * (scale : ℂ) = 1 :=
      inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hscale)
    calc
      (Bpatch * J') i j = ⟪U' i,W' j⟫_ℂ := h
      _ = ⟪U₁ i,W₁ j⟫_ℂ := by
        rw [show U₁ i = (scale:ℂ) • U' i by rfl,
          show W₁ j = ((scale:ℂ)⁻¹) • W' j by rfl,
          inner_smul_left, inner_smul_right]
        simp only [Complex.star_def, Complex.conj_ofReal]
        field_simp [ne_of_gt hscale]
  have hMg : 0 ≤ Mg := by
    dsimp [Mg]
    have hOrd : 0 ≤ Cfamily.ordinaryMass := Cfamily.ordinaryMass_pos.le
    positivity
  have hFGbound : ∀ i, ‖Fg i‖ ≤ Mg := by
    intro i
    exact (hFbound i).trans (le_max_left _ _)
  have hGGbound : ∀ i, ‖Gg i‖ ≤ Mg := by
    intro i
    exact (hGbound i).trans (le_max_right _ _)
  let patchCorrection : Matrix (Fin pairs) (Fin pairs) ℂ :=
    (physicalT3MatchedSiteCovariance y o loc correction).submatrix
      (fun i => (rgBerezinCoordinateIndex T).symm
        (((patchT' (e' i).1).white (e' i).2).val.1))
      (fun j => (rgBerezinCoordinateIndex T).symm
        (((patchT' (e' j).1).black (e' j).2).val.1))
  let patchBase : Matrix (Fin pairs) (Fin pairs) ℂ := fun i j =>
    physicalT3MatchedSiteCovariance y o loc fast
      ((rgBerezinCoordinateIndex T).symm
        (((patchT' (e' i).1).white (e' i).2).val.1))
      ((rgBerezinCoordinateIndex T).symm
        (((patchT' (e' j).1).black (e' j).2).val.1))
  have hFG' : ∀ i j, (patchBase + patchCorrection) i j = ⟪Fg i,Gg j⟫_ℂ := by
    simpa only [patchBase, patchCorrection, Matrix.add_apply] using hFG
  have hPgram : ∀ i j, P' i j = ⟪Fg i,Gg j⟫_ℂ := by
    intro i j
    rw [← hFG' i j]
    have hpatchWhite :
        ((patchT' (e' i).1).white (e' i).2).val.1 = (x' i : X[T]) := by
      simp [patchT', patchT, torusEntropyPatches_quotientPatchSupport, x', x,
        e', e, patch, quotientHex, whiteVertex]
    have hpatchBlack :
        ((patchT' (e' j).1).black (e' j).2).val.1 = (z' j : X[T]) := by
      simp [patchT', patchT, torusEntropyPatches_quotientPatchSupport, z', z,
        e', e, patch, quotientHex, blackVertex]
    have hbaseij : patchBase i j =
        bare (o ((x' i : HexCoord) : X[T])) (o ((z' j : HexCoord) : X[T])) := by
      simp only [patchBase, physicalT3MatchedSiteCovariance, Equiv.apply_symm_apply]
      rw [hpatchWhite, hpatchBlack]
      simp only [fast, whiteVertex, blackVertex]
      rw [hK]
      have hsw := hs (x' i : X[T]) false
      have hsb := hs (z' j : X[T]) true
      rw [hsw, hsb]
    have hcorrij : patchCorrection i j = J' i j := by
      simp only [patchCorrection, J', Matrix.submatrix_apply]
      rw [hpatchWhite, hpatchBlack]
    simp only [P', Matrix.of_apply, Matrix.add_apply, hbaseij, hcorrij]
  have hU₀' : ∀ i, ‖U₀ (x' i)‖ ≤
      Real.sqrt (16 * (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
        (2*Real.pi)^2) := by
    intro i
    exact hU₀ _
  have hW₀' : ∀ i, ‖W₀ (z' i)‖ ≤
      Real.sqrt (16 * (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
        (2*Real.pi)^2) := by
    intro i
    exact hW₀ _
  have hbase' : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight w d * y d *
      bare (x + honeycombOffset d) z) =
      (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ := by
    simpa only [bare] using hbase
  have hb₀ : 0 ≤ Real.sqrt (16 *
      (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
        (2*Real.pi)^2) := Real.sqrt_nonneg _
  have hUL : Real.sqrt (16 *
      (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
        (2*Real.pi)^2) + 3*e₀*scale ≤ η/2 := by linarith
  have hWR : Real.sqrt (16 *
      (2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val))^2 /
        (2*Real.pi)^2) + e₁/scale ≤ η/4 := by linarith
  let Bbb := Cₚ
  let Kdet := ∏ v, ‖((chart (h.1 v) (tag v)).patchMatrix w y).det‖
  let residual := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist
    (Bbb.submatrix bs ws)‖
  let cost (v : Fin (k+1)) := Real.exp (η * (chart (h.1 v) (tag v)).n) *
    (1+(4*(1+Real.sqrt (Mg^2))/η)*(3*Real.sqrt (Mg^2)))^
      (Fintype.card (chart (h.1 v) (tag v)).selected.Residual)
  have htreeLength : tree.toList.length = k := by
    rw [Finset.length_toList]
    apply Nat.add_right_cancel (m := 1)
    simpa only [tree, Fintype.card_fin] using wickSpanningTrees_card h.2.2.1.property
  have hpatch :
      residual * (∏ v, ‖((chart (h.1 v) (tag v)).patchMatrix w y).det‖) ≤
        (4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k) * ∏ v, cost v := by
    let p := h.1
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let A := Bbb.submatrix b v
    let residual' := ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist A‖
    let K := (4*Real.exp 4)^(physicalT3OuterEmittedDegree h / 2 + k)
    let missing := ∑ i, Fintype.card (patch tag i).Residual
    let pairs := ∑ i, (chart (h.1 i) (tag i)).n
    let deleted := pairs - firstTreeRoleCount role .fastBlack + tree.toList.length
    let Kdet := ∏ i, ‖((chart (h.1 i) (tag i)).patchMatrix w y).det‖
    have Hpatch := physicalT3_uvPrincipalTreeResidual_mul_patch_le_of_ballLift
      y w (by
        intro j
        fin_cases j <;> simp [hy₀, hy₁, hy₂]) p
      (fun i => chart (h.1 i) (tag i)) h.2 o
      ho (fun v l l' r hpos => hadj v (tag v) l l' r hpos)
      loc bare correction U₀ W₀ hη hMg hUL hWR hU₀ hW₀ hbase'
      U₁ W₁ Fg Gg hJgram' hPgram hU₁ hW₁ hFGbound hGGbound
    let fastBlack := firstTreeRoleCount role .fastBlack
    have hcount : 2 * (pairs-fastBlack) = physicalT3OuterEmittedDegree h := by
      have hcard : Fintype.card (Z tag) = pairs := by simp [Z, pairs, n]
      have hc := Hpatch.2
      change 2 * (Fintype.card (Z tag) - fastBlack) =
        firstTreeRoleCount role .external at hc
      rw [hcard] at hc
      simpa only [physicalT3OuterEmittedDegree, p, label, role] using hc
    have hremoved : pairs-fastBlack = physicalT3OuterEmittedDegree h / 2 := by omega
    have hlocal : residual * Kdet ≤
        (Real.exp (η * (pairs : ℝ)) *
          (1+(4*(1+Mg)/η)*(3*Mg))^missing) *
          (4*Real.exp 4)^(pairs-fastBlack+tree.toList.length) := by
      simpa [p, label, role, tree, hist, residual, residual', A, Bbb,
        pairs, Z, missing, deleted, hCfast] using Hpatch.1
    have hprod : (∏ i, cost i) = Real.exp (η*(pairs:ℝ)) *
        (1+(4*(1+Mg)/η)*(3*Mg))^missing := by
      simp only [cost, patch, Finset.prod_mul_distrib, ← Real.exp_sum,
        Finset.prod_pow_eq_pow_sum, pairs, Nat.cast_sum, missing, Finset.mul_sum,
        Real.sqrt_sq_eq_abs, abs_of_nonneg hMg]
    have hK : (4*Real.exp 4)^(pairs-fastBlack+tree.toList.length) = K := by
      rw [hremoved, htreeLength]
    rw [hK, ← hprod] at hlocal
    exact hlocal.trans_eq (mul_comm _ _)
  simpa only [uvPrincipalAllocatedPatchPrice, Bbb, residual, Kdet, cost,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hMg] using hpatch

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

