-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMass
import TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import Mathlib.Tactic

/-! # Running field mass with physical source positions fixed -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- Relative offsets of a fixed physical source tuple when the
fermion pivot varies. Every mark uses the same shift. -/
@[expose] def SourceRGTupleOffsetFiber {J X : Type*} [AddCommGroup X] (site : J → X) :=
  {u : J → X // ∃ t : X, ∀ k, u k = site k + t}

/-- For a fixed tuple, centering the fields at their pivot restricts
the source offsets to a common translate. Any physical mark
determines the inverse change of coordinates. -/
@[expose] def sourceRGFixedTupleOffsetEquiv {I J L X : Type*} [AddCommGroup X]
    (pivot : I) (pin : J) (site : J → X) :
    (I → L × X) ≃ ({z : I → L × X // (z pivot).2 = 0} × SourceRGTupleOffsetFiber site) where
  toFun z := (⟨fun i => ((z i).1, (z i).2 - (z pivot).2), sub_self _⟩,
    ⟨fun k => site k - (z pivot).2, ⟨-(z pivot).2, fun _ => sub_eq_add_neg _ _⟩⟩)
  invFun u i := ((u.1.val i).1, (u.1.val i).2 - (u.2.val pin - site pin))
  left_inv z := by
    funext i
    refine Prod.ext rfl ?_
    change (z i).2 - (z pivot).2 - (site pin - (z pivot).2 - site pin) = (z i).2
    abel
  right_inv := by
    rintro ⟨z, offsets⟩
    obtain ⟨t, ht⟩ := offsets.property
    have hp : offsets.val pin - site pin = t := by
      rw [ht pin, add_sub_cancel_left]
    apply Prod.ext
    · apply Subtype.ext
      funext i
      refine Prod.ext rfl ?_
      change (z.val i).2 - (offsets.val pin - site pin) -
        ((z.val pivot).2 - (offsets.val pin - site pin)) = (z.val i).2
      rw [hp, z.property]
      abel
    · apply Subtype.ext
      funext k
      change site k - ((z.val pivot).2 - (offsets.val pin - site pin)) = offsets.val k
      rw [hp, z.property, ht k]
      abel

/-- The weighted field row for a fixed ordered physical source tuple.
All field labels and positions remain available for summation.
The weight also includes the separations between the sources. -/
@[expose] noncomputable def sourceRGMixedRunningFixedMarkRow
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge) (z : Fin f → JetLeg × (ℤ × ℤ)) : ℝ :=
  let s := infraredScale D.shell j
  let α := fun i => (z i).1
  let x := fun i => (z i).2
  let X := Set.range (fun i => rgIntegerDisplacement (x i)) ∪
    Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1))
  ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α x e‖ *
    Real.exp (κ * Real.sqrt (s * Metric.diam X))

set_option backward.isDefEq.respectTransparency false in
private theorem fixedMarkRow_eq_relative
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j : ℕ) (κ : ℝ) {f m : ℕ}
    (pivot : Fin f) (pin : Fin m) (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    let site (k : Fin m) := selectedPatchFourierCoord (e k).1
    let typ (k : Fin m) := (e k).2
    let coords := sourceRGFixedTupleOffsetEquiv (L := JetLeg) pivot pin site
    ∀ z, sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e z =
      sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ ((coords z).1, (coords z).2.val) := by
  intro w hAnalytic site typ coords z
  let s := infraredScale D.shell j
  let t := -(z pivot).2
  let row := sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e
  let relative := sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ
  let α := fun i => (z i).1
  let x := fun i => (z i).2
  let X : Set (ℝ × ℝ) := Set.range (fun i => rgIntegerDisplacement (x i)) ∪
    Set.range (fun k => rgIntegerDisplacement (site k))
  let X' : Set (ℝ × ℝ) := Set.range (fun i => rgIntegerDisplacement (x i + t)) ∪
    Set.range (fun k => rgIntegerDisplacement (site k + t))
  have hAdd (a b : ℤ × ℤ) :
      selectedPatchFourierCoord (a + b) =
        selectedPatchFourierCoord a + selectedPatchFourierCoord b := by
    refine Prod.ext rfl ?_
    change -(a.2 + b.2) = -a.2 + -b.2
    omega
  have hInv (a : ℤ × ℤ) :
      selectedPatchFourierCoord (selectedPatchFourierCoord a) = a := by
    ext <;> simp [selectedPatchFourierCoord]
  have hRealAdd (a b : ℤ × ℤ) : rgIntegerDisplacement (a + b) =
      rgIntegerDisplacement a + rgIntegerDisplacement b :=
    Prod.ext (Int.cast_add a.1 b.1) (Int.cast_add a.2 b.2)
  have hImage : X' = (fun u => u + rgIntegerDisplacement (t)) '' X := by
    simp only [X, X', Set.image_union, ← Set.range_comp, hRealAdd]
    rfl
  have hDiam : Metric.diam X' = Metric.diam X := by
    rw [hImage, (isometry_add_right (rgIntegerDisplacement (t))).diam_image]
  have hShift := norm_sourceRGMixedRunningChild_translate_of_analytic Q Kf L M sites y
    D g H V j mask α x e (selectedPatchFourierCoord (t))
    (fun E u => hAnalytic E f α u)
  simp only [hInv] at hShift
  have hRel : relative ((coords z).1, (coords z).2.val) =
      ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α
        (fun i => x i + t) (fun k => (selectedPatchFourierCoord (site k + t), typ k))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X')) := by
    simp only [relative, sourceRGMixedRunningRootedRow, coords, sourceRGFixedTupleOffsetEquiv,
      Equiv.coe_fn_mk, s, t, x, α, X', sub_eq_add_neg]
  change row z = relative ((coords z).1, (coords z).2.val)
  rw [hRel, hDiam]
  change ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α x e‖ *
    Real.exp (κ * Real.sqrt (s * Metric.diam X)) = _
  simpa only [site, typ, hAdd, hInv, norm_mul, w] using
    congrArg (fun b : ℝ => ‖(s : ℂ) ^ jetWordOrder α‖ * b *
      Real.exp (κ * Real.sqrt (s * Metric.diam X))) hShift.symm

set_option backward.isDefEq.respectTransparency false in
/-- The field mass at fixed physical marks is exactly the relative
field row restricted to offsets that are a common translate of the
original tuple. In a merger each marked child can use its own shift
without summing over the separations of its marks. -/
theorem sourceRGMixedRunningRootedRow_offsetFiber_of_fixedMarks
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j : ℕ) (κ : ℝ) {f m : ℕ}
    (pivot : Fin f) (pin : Fin m) (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    let site (k : Fin m) := selectedPatchFourierCoord (e k).1
    let typ (k : Fin m) := (e k).2
    let I := {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)
    let eligible : Set I := {u | ∃ t : ℤ × ℤ, ∀ k, u.2 k = site k + t}
    let row := sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e
    let relative := eligible.indicator (sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ)
    (Summable relative ↔ Summable row) ∧ (∑' z, relative z) = ∑' z, row z := by
  classical
  intro w hAnalytic site typ I eligible row relative
  let E₀ : ({z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} ×
      SourceRGTupleOffsetFiber site) ≃ eligible :=
    { toFun := fun u => ⟨(u.1, u.2.val), u.2.property⟩
      invFun := fun u => (u.val.1, ⟨u.val.2, u.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := (sourceRGFixedTupleOffsetEquiv (L := JetLeg) pivot pin site).trans E₀
  let rel := sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ
  have hr : row = (fun u : eligible => rel u.val) ∘ E :=
    funext (fixedMarkRow_eq_relative Q Kf L M sites y D g H V j κ pivot pin mask e hAnalytic)
  refine ⟨?_, ?_⟩
  · rw [hr, E.summable_iff]
    exact (summable_subtype_iff_indicator (s := eligible) (f := rel)).symm
  · rw [hr]
    exact (tsum_subtype eligible rel).symm.trans (E.tsum_eq (fun u : eligible => rel u.val)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The first physical mark determines the translation from a
field-rooted configuration. The fixed-position field row therefore
embeds in the fully summed child budget at the same scale and exponent.
Coincident physical marks are allowed. -/
theorem sourceRGMixedRunningFixedMarkRow_sum_le_of_markedChildBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j : ℕ) (κ : ℝ) (B : ℕ → ℕ → ℝ) {f m : ℕ}
    (pivot : Fin f) (pin : Fin m) (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    SourceRGRunningMarkedChildMassBound D g H V w j κ B →
    let row := sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e
    Summable row ∧ ∑' z, row z ≤ (f.factorial : ℝ) * B f m := by
  classical
  intro w hAnalytic hBudget row
  let Lattice := ℤ × ℤ
  let T := {z : Fin f → JetLeg × Lattice // (z pivot).2 = 0} × (Fin m → Lattice)
  let site (k : Fin m) := selectedPatchFourierCoord (e k).1
  let typ (k : Fin m) := (e k).2
  let coords := sourceRGFixedTupleOffsetEquiv (L := JetLeg) pivot pin site
  let toRelative (z : Fin f → JetLeg × Lattice) : T := ((coords z).1, (coords z).2.val)
  have hInjective : Function.Injective toRelative := by
    intro z z' he
    exact coords.injective (Prod.ext (congrArg (fun u : T => u.1) he)
      (Subtype.ext (congrArg (fun u : T => u.2) he)))
  let relative := sourceRGMixedRunningRootedRow D g H V w j κ pivot mask typ
  have hSummable : Summable relative ∧ ∑' u, relative u ≤ (f.factorial : ℝ) * B f m :=
    hBudget f m (Nat.ne_of_gt (Nat.zero_lt_of_lt pin.isLt)) pivot mask typ
  have hRowEq : ∀ z, row z = relative (toRelative z) :=
    fixedMarkRow_eq_relative Q Kf L M sites y D g H V j κ pivot pin mask e hAnalytic
  have hNN (u : T) : 0 ≤ relative u := by
    unfold relative sourceRGMixedRunningRootedRow
    positivity
  have hS := hSummable.1.comp_injective hInjective
  refine ⟨(funext hRowEq).symm ▸ hS, ?_⟩
  rw [funext hRowEq]
  exact (tsum_comp_le_tsum_of_inj hSummable.1 hNN hInjective).trans hSummable.2

/-- The fixed physical mark row at the initial scale uses the common
marked first-step norm. This is the initial condition for propagation
through later mergers. -/
theorem sourceRGMixedRunningFixedMarkRow_zero_sum_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} [TopologicalSpace ι] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (a c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hscale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a.val)
    (hs₁ : infraredScale D.shell 0 ≤ 1) {f m : ℕ} (pivot : Fin f) (pin : Fin m)
    (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let B := firstBulkSourceMarkedNorm w a c σ
    B < ⊤ →
    let row := sourceRGMixedRunningFixedMarkRow D g H V w 0 κ mask e
    Summable row ∧ ∑' z, row z ≤ sourceRGInitialMarkedChildBudget c σ B f m := by
  intro w B hB row
  let N (d l : ℕ) := sourceRGInitialMarkedChildBudget c σ B d l / (d.factorial : ℝ)
  have h := sourceRGMixedRunningFixedMarkRow_sum_le_of_markedChildBudget
    Q Kf L M sites y D g H V 0 κ N pivot pin mask e
    (fun E n α x => sourceRGSourceFieldDifference_zeroScale_analyticAt_of_markedNorm
      D g H V w a c σ hσ hB (F := E) n α x)
    (sourceRGRunningMarkedChildMassBound_zero_of_markedNorm
      Q Kf L M sites y D g H V a c σ hσ hκ hscale hs₁ hB)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  dsimp only [N]
  exact mul_div_cancel₀ _ (by positivity : (f.factorial : ℝ) ≠ 0)

end TiltedIsing.Impl.RG

end
