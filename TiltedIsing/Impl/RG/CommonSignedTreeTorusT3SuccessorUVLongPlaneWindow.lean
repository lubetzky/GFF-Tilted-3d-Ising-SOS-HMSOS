-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlane
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # The plane UV position window before the receiving test -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The physical plane window uses the moving external kernel in the
original colour fields. Black and white slots carry reciprocal field
units, in the same order as the plane outer cumulant. -/
@[expose] noncomputable def uvUnaryPlaneWindowEmit {n d : ℕ}
    (site : Fin n → Pt) (sites : ℕ ≃ HexCoord) (u : ℂ) (kernel : Pt → ℂ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace d :=
  let point j := torusFirstStepModeCoordinates (firstTreeWindowSite sites d j)
  firstStepGaussianLinearGeneratorMap
    (fun i j => u * kernel (site i - point j))
    (fun i j => u⁻¹ * kernel (point j - site i))

/-- A coefficient of the unprojected plane wave is the convolution
on the very output address used in the unary length. Both colour
mismatches vanish before taking any absolute value. -/
theorem uvUnaryPlaneWindowEmit_apply {n d : ℕ}
    (site : Fin n → Pt) (sites : ℕ ≃ HexCoord) (u : ℂ) (kernel : Pt → ℂ)
    (i : Fin n) (white : Bool) (j : Fin (2 * d)) :
    let x := torusFirstStepModeCoordinates (firstTreeWindowOutput sites d j).2
    (uvUnaryPlaneWindowEmit site sites u kernel
      (if white then whiteVector i else blackVector i)) j =
      if white = decide (d ≤ j.val) then
        if white then u⁻¹ * kernel (x - site i) else u * kernel (site i - x)
      else 0 := by
  intro x
  classical
  let point (k : Fin d) := torusFirstStepModeCoordinates (firstTreeWindowSite sites d k)
  have hb (k : Fin d) : blackVector k j = if k.val = j.val then 1 else 0 := by
    simp only [blackVector, Pi.single_apply, Fin.ext_iff, Fin.val_castLE, eq_comm]
  have hw (k : Fin d) : whiteVector k j = if d + k.val = j.val then 1 else 0 := by
    simp only [whiteVector, Pi.single_apply, Fin.ext_iff, eq_comm]
  by_cases hj : j.val < d
  · let k : Fin d := ⟨j.val, hj⟩
    have hx : x = point k := by simp [x, point, k, firstTreeWindowOutput, hj, firstTreeWindowSite]
    have hlow : ¬ d ≤ j.val := by omega
    cases white
    · simp only [uvUnaryPlaneWindowEmit, Bool.false_eq_true, ite_false,
        firstStepGaussianLinearGeneratorMap_black, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hb, hlow, decide_false, ite_true, hx]
      have he (v : Fin d) : v.val = j.val ↔ v = k := (Fin.ext_iff (a := v) (b := k)).symm
      simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, point]
    · simp only [uvUnaryPlaneWindowEmit, ite_true, firstStepGaussianLinearGeneratorMap_white,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, hlow, decide_false, Bool.true_eq_false, ite_false]
      apply Finset.sum_eq_zero
      intro k _
      simp only [show ¬d + k.val = j.val by omega, ite_false, mul_zero]
  · let k : Fin d := ⟨j.val - d, by omega⟩
    have hx : x = point k := by simp [x, point, k, firstTreeWindowOutput, hj, firstTreeWindowSite]
    have hhigh : d ≤ j.val := by omega
    cases white
    · simp only [uvUnaryPlaneWindowEmit, Bool.false_eq_true, ite_false,
        firstStepGaussianLinearGeneratorMap_black, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hb, hhigh, decide_true]
      apply Finset.sum_eq_zero
      intro k _
      simp only [show ¬k.val = j.val by omega, ite_false, mul_zero]
    · simp only [uvUnaryPlaneWindowEmit, ite_true, firstStepGaussianLinearGeneratorMap_white,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, hhigh, decide_true, hx]
      have he (v : Fin d) : d + v.val = j.val ↔ v = k := by
        rw [Fin.ext_iff]
        change d + v.val = j.val ↔ v.val = j.val - d
        omega
      simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, point]

/-- The independent plane row uses the shell-zero spatial covariance on
its own primitive and the moving external kernel in its own output
window. The exterior coordinate and its sign are the original
`torusFirstStepBBFCoordinateEntry`. -/
theorem physicalT3_planeUnaryUVOrder_amplitude_of_windowKernel
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    {n d : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) (U : Finset (Fin (2 * d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : ↥inputs) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) d) :
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    let external := K.externalKernel S.member
    let u : ℂ := Real.sqrt C.scale
    let emit := uvUnaryPlaneWindowEmit site sites u external
    let R := physicalT3PlaneOuterOrderRows D β ξ K.weights
      (fun a b => fast (site a - site b)) loc emit inputs 0 [] U
    let word := vacuumBarePlanarWords (fun _ : Fin 1 => P.val)
    let label := firstTreeInputSlotLabel word
    let wave (a : HexVertex) (j : Fin (2 * d)) :=
      let p := torusFirstStepModeCoordinates a.1
      let x := torusFirstStepModeCoordinates (firstTreeWindowOutput sites d j).2
      if a.2 = decide (d ≤ j.val) then
        if a.2 then u⁻¹ * external (x - p) else u * external (p - x)
      else 0
    R.amplitude ⟨(fun _ : Fin 1 => P), Fin.elim0, h⟩ =
      vacuumPlanarAllocatedAmplitude D β ξ K.weights P.val [] *
        torusFirstStepBBFCoordinateEntry
          (fun a b => fast (torusFirstStepModeCoordinates (label a).1 -
            torusFirstStepModeCoordinates (label b).1))
          (firstTreeInputWordFamily word) (fun j => !(label j).2) id id (wave ∘ label) U h := by
  intro fast external u emit R word label wave
  have hwave (Q : TorusFirstTreesPlanarInput) (hQ : Q ∈ inputs) (x : HexVertex)
      (hx : x ∈ Q.support) :
      emit (if x.2 then whiteVector (loc x) else blackVector (loc x)) = wave x := by
    funext j
    simp only [emit, uvUnaryPlaneWindowEmit_apply, hsite Q hQ x hx, wave]
  exact physicalT3_planeUnaryUVOrder_amplitude_of_siteReadout
    D β ξ K.weights site loc emit wave fast inputs U hsite hwave P h

/-- There are no selected covariance lines at the one-child plane vertex.
The residual determinant keeps its original contraction sign, and the
outgoing product keeps the original ordered exterior coordinate. -/
theorem uvUnaryPlane_BBF_eq_residual_mul_outgoing
    (P : Fin 1 → TorusFirstTreesPlanarInput) {d : ℕ}
    (h : PhysicalFieldBarePlanarHistory P d)
    (C : Pt → ℂ) (wave : HexVertex → GeneratorSpace d) (U : Finset (Fin (2*d))) :
    let word := vacuumBarePlanarWords P
    let lab := firstTreeInputSlotLabel word
    let site i := torusFirstStepModeCoordinates (lab i).1
    let colour i := !(lab i).2
    let role := firstTreeChoiceRole colour h.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.1.property)
    let K a b := C (site a - site b)
    let A := (Matrix.of K).submatrix (firstTreeRoleBlackSlot role h.1.property)
      (firstTreeRoleWhiteSlot role h.1.property)
    let tree := h.2.1.val
    let hist := h.2.2.1.val
    let out := h.2.2.2
    torusFirstStepBBFCoordinateEntry K (firstTreeInputWordFamily word) colour id id (wave ∘ lab) U h =
      (f.wickSign * (contractionHistorySign hist : ℂ) *
        outerResidualIntegral tree f.blackVertex f.whiteVertex hist A) *
      (∏ i, wave (lab (firstTreeRoleExternalSlot role h.1.property i)) (out i)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ _ (fun i => Pi.single (out i) 1)) := by
  intro word lab site colour role f K A tree hist out
  have hcard := wickSpanningTrees_card h.2.1.property
  simp only [Fintype.card_fin] at hcard
  have hlen : tree.toList.length = 0 := by
    rw [Finset.length_toList]
    change h.2.1.val.card = 0
    omega
  have hp : contractionCovarianceProduct A hist = 1 := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    have empty : IsEmpty (Fin tree.toList.length) := by rw [hlen]; infer_instance
    exact Finset.prod_of_isEmpty _
  change (f.wickSign * (contractionHistorySign hist : ℂ) * contractionCovarianceProduct A hist *
    outerResidualIntegral tree f.blackVertex f.whiteVertex hist A) * _ * _ = _
  rw [hp, mul_one]
  rfl

/-- Open the same finite plane evaluator below the original upper
child, with that child's slot mask still present. At shell zero this
substitution uses the unprojected position window, so the independent
plane length split acts before the upper receiving test. -/
theorem physicalT3_planeUVWindow_preparedChild_total
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D₀ : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    {n d : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ)
    {p : Fin 2 → ℝ × ℝ} (J : JetKernel p) (gc : JetKernelOneStepPairingData p)
    (A : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (k : ℕ) → Hist k)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {q r : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + r)}
    {W : Finset (Fin (q + q) → JetLeg × Pt)}
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (α : Fin r → JetLeg) (x : Fin r → Pt) (v : PhysicalT3ProductionVertex a [] W) :
    let fast : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeLatticeRow S.family S.member O 0 (site a - site b)
    let emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d :=
      uvUnaryPlaneWindowEmit site sites (Real.sqrt C.scale : ℂ) (K.externalKernel S.member)
    let read := physicalT3PlaneOuterOrder D₀ β ξ K.weights fast loc emit inputs
    let rows := physicalT3PlaneOuterOrderRows D₀ β ξ K.weights fast loc emit inputs
    let slots := physicalT3PlaneChildWord α x v 0
    let prepare := physicalT3PlanePrepared A F H l gc (physicalT3PlaneOuterRaw J sites orders read) 0
    let preparedRows := physicalT3PlanePreparedRows A F H l gc
      (physicalT3PlaneOuterRawRows J sites orders rows) 0
    (physicalT3PlaneVertexChild mask (fun _ => preparedRows) α x v 0).total =
      sourceRGRawMaskedInput a mask (fun i => prepare (subword [] v.1 i))
        0 (Prod.fst ∘ slots) (Prod.snd ∘ slots) := by
  intro fast emit read rows slots prepare preparedRows
  exact physicalT3PlanePreparedChild_total_of_outerTotals A F H l gc _ _
    (physicalT3PlaneOuterRawRows_total_of_orderTotals J sites orders read rows
      (physicalT3PlaneOuterOrderRows_total D₀ β ξ K.weights fast loc emit inputs)) 0 mask α x v 0

end TiltedIsing.Impl.RG.Packet3
