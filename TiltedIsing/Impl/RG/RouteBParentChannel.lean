-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSignedVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChannelSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineShell
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceScaleGap
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedInheritedSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBulkConnectedResponse
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickIntegratedComparison
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickLineBirthMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCofactorBirthSum
import Mathlib.Tactic

/-! # Parent-line bounds for tested Wick histories below the restart -/

public section

open MeasureTheory TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Bound the residual integral of a complete inherited BBF history,
leaving every weighted tree line in the parent-edge coordinates.
The source tests can then choose between integrated and pointwise
line bounds at their own pins. -/
theorem packet9_centeredChannel_weightedParent_le
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ κWide c₁ cΓ M : ℝ} (hΓ : 0 ≤ cΓ)
    (hg : D.item5ShellControl j g κWide c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let s := infraredScale D.shell j
    let C : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance g.value (α i) (β k) (l i) (m k)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let w i := Real.exp (κ * conditionalRGScaledEdgeLength s (l (bi i)).2 (m (wi i)).2)
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ * (∏ i, w i) ≤
      ((cΓ * s) ^ (q - h.1.val.toList.length) *
        ((∏ i, item5CenteredLegCost (M * s) s (α (contractionResidualBlack h.2.val i))
          (l (contractionResidualBlack h.2.val i)).1) *
         ∏ i, item5CenteredLegCost (M * s) s (β (contractionResidualWhite h.2.val i))
          (m (contractionResidualWhite h.2.val i)).1)) *
      ∏ v, ‖C (bi (key v)) (wi (key v))‖ * w (key v) := by
  intro s C bi wi w key
  rw [← jetKernelOneStep_parent_row_product h.1.val h.1.property root h.2.val C w]
  obtain ⟨t, -, hdet⟩ := wickResidualIntegral_norm_le_at_cube_point h.1.val
    h.1.property a.blackVertex a.whiteVertex C h.2.val
  have hgram := item5_centeredResidual_det_le_of_shell j hg hΓ a h t α β l m haxes
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  simp only [renormalizedVertexBBFChannel, norm_mul, hε, firstTree_unitSign_norm, one_mul]
  change ((‖contractionCovarianceProduct C h.2.val‖ *
    ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C t h.2.val).det‖) *
    renormalizedExternalExtractionCost n) * (∏ i, w i) ≤ _
  rw [renormalizedExternalExtractionCost_eq_one, mul_one]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hdet.trans hgram) (norm_nonneg _))
    (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)).trans_eq (by ac_rfl)

/-- Interpolating the two ordinary shell controls keeps a reduced
spatial weight on a pinned parent line. Its scale power interpolates
between the Gram bound and the integrated line bound. -/
theorem packet9_centeredLine_weightedPointwise
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ c₁ cΓ M θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hΓ : 0 ≤ cΓ)
    (hg : D.item5ShellControl j g κ c₁ cΓ M)
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none)
    (l m : JetLeg) (x : Pt) :
    let s := infraredScale D.shell j
    let z := ‖sineWickCovariance g.value α β (l, x) (m, 0)‖
    let p := item5CenteredLegCost (M * s) s α l
    let q := item5CenteredLegCost (M * s) s β m
    z * jetKernelOneStepLineWeight (θ * κ) s x ≤
      ((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ := by
  intro s z p q
  let F (x : Pt) := ‖sineWickCovariance g.value α β (l, x) (m, 0)‖ *
    jetKernelOneStepLineWeight κ s x
  have hF : Summable F ∧ (∑' x, F x) ≤ (c₁ / s) * p * q := by
    simpa only [F, p, q, s, zero_add, sub_zero] using
      (centeredLine_rows_of_shell j g hg l m α β 0 0 haxes).1
  have hF₀ (x : Pt) : 0 ≤ F x :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hpoint : z ≤ (cΓ * s) * p * q :=
    packet9_centeredLine_pointwise j hg hΓ α β (l, x) (m, 0) haxes
  let w := jetKernelOneStepLineWeight κ s x
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hweight : jetKernelOneStepLineWeight (θ * κ) s x = w ^ θ := by
    dsimp only [w, jetKernelOneStepLineWeight]
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hweight]
  calc
    _ = z ^ (1 - θ) * (z * w) ^ θ := by
      rw [Real.mul_rpow hz hw, ← mul_assoc, ← Real.rpow_add_of_nonneg hz
        (sub_nonneg.mpr hθ') hθ, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hz hpoint (sub_nonneg.mpr hθ'))
      (Real.rpow_le_rpow (hF₀ x) ((hF.1.le_tsum x (fun y _ => hF₀ y)).trans hF.2) hθ)
      (Real.rpow_nonneg (hF₀ x) _) (Real.rpow_nonneg (hz.trans hpoint) _)

/-- A fixed relative parent row can move either endpoint. Its integrated
bound and its reduced-weight pointwise bound are uniform in both
relative offsets and use the same two centered leg prices. -/
theorem packet9_centeredParentRow_mixedBounds
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ c₁ cΓ M θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hΓ : 0 ≤ cΓ)
    (hg : D.item5ShellControl j g κ c₁ cΓ M)
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none)
    (l m : JetLeg) (u v : Pt) (rev : Bool) :
    let s := infraredScale D.shell j
    let p := item5CenteredLegCost (M * s) s α l
    let q := item5CenteredLegCost (M * s) s β m
    let L (x : Pt) := if rev then u else u + x
    let R (x : Pt) := if rev then v + x else v
    let row (rate : ℝ) (x : Pt) :=
      ‖sineWickCovariance g.value α β (l, L x) (m, R x)‖ *
        jetKernelOneStepLineWeight rate s (L x - R x)
    (Summable (row κ) ∧ (∑' x, row κ x) ≤ (c₁ / s) * p * q) ∧
      ∀ x, row (θ * κ) x ≤ ((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ := by
  intro s p q L R row
  have hsum := centeredLine_rows_of_shell j g hg l m α β u v haxes
  refine ⟨?_, fun x => ?_⟩
  · cases rev
    · exact hsum.1
    · exact hsum.2
  · have he := sineWickCovariance_translate g.value g.translate α β (R x)
      (l, L x - R x) (m, 0)
    simp only [sub_add_cancel, zero_add] at he
    change ‖sineWickCovariance g.value α β (l, L x) (m, R x)‖ *
      jetKernelOneStepLineWeight (θ * κ) s (L x - R x) ≤ _
    rw [he]
    exact packet9_centeredLine_weightedPointwise j hθ hθ' hΓ hg α β haxes l m (L x - R x)

/-- The complete inherited BBF history is bounded by the product of the
rows with their original relative offsets. Each row is evaluated at
the difference of its child and parent pivots, including when the
black endpoint lies at the parent. -/
theorem packet9_centeredChannel_relativeParent_le
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ κWide c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j g κWide c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (α β : Fin q → Option (Fin 2))
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none)) :
    let s := infraredScale D.shell j
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let B (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
    let W (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
    let C : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance g.value (α i) (β k) (B i) (W k)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    let row v t :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v t
      ‖sineWickCovariance g.value (α (bi (key v))) (β (wi (key v))) E.1 E.2‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ *
        (∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s (B (bi i)).2 (W (wi i)).2)) ≤
      ((cΓ * s) ^ (q - h.1.val.toList.length) *
        ((∏ i, item5CenteredLegCost (M * s) s (α (contractionResidualBlack h.2.val i))
          (B (contractionResidualBlack h.2.val i)).1) *
         ∏ i, item5CenteredLegCost (M * s) s (β (contractionResidualWhite h.2.val i))
          (W (contractionResidualWhite h.2.val i)).1)) *
      ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected root v)) := by
  intro s z B W C bi wi key G row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost (ax : Option (Fin 2)) (leg : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s ax leg := by
    cases ax <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  refine (packet9_centeredChannel_weightedParent_le j hΓ hg a h root α β B W haxes).trans ?_
  dsimp only
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod₀
    · exact fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    · intro v _
      let f := sineWickCovariance g.value (α (bi (key v))) (β (wi (key v)))
      let t := x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected root v)
      let rate := κ * Real.sqrt (Real.sqrt 2)
      have he := jetKernelOneStepParentRow_eq a f
        (sineWickCovariance_translate g.value g.translate _ _) rate s root pivot h y x v
      have hr : row v t = ‖f (B (bi (key v))) (W (wi (key v)))‖ *
          jetKernelOneStepLineWeight rate s ((B (bi (key v))).2 - (W (wi (key v))).2) :=
        mul_left_cancel₀ (pow_ne_zero 2 hs.ne') he
      change ‖f (B (bi (key v))) (W (wi (key v)))‖ *
        Real.exp (κ * conditionalRGScaledEdgeLength s (B (bi (key v))).2 (W (wi (key v))).2) ≤ row v t
      rw [hr]
      exact mul_le_mul_of_nonneg_left (sourceWickEdgeWeight_le_lineWeight κ s hκ hs.le _ _) (norm_nonneg _)
  · exact mul_nonneg (pow_nonneg (mul_nonneg hΓ hs.le) _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => hcost _ _)
        (Finset.prod_nonneg fun _ _ => hcost _ _))

/-- Replacing the integrated estimate by the reduced-weight pointwise
estimate multiplies the parent-line budget by one scale gain for each
sourced nonroot child. The root is charged no line. -/
theorem packet9_parentLineBudget_eq_of_pins {r m : ℕ}
    (owner : Fin (m + 1) → Fin (r + 1)) {c₁ cΓ s θ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hs : 0 < s) :
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)
    (∏ i : {i : Fin (r + 1) // i ≠ owner 0},
      if i.val ∈ Set.range owner then (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ else c₁ / s) =
      (c₁ / s) ^ r * ((cΓ / c₁) * s ^ 2) ^ ((1 - θ) * (pins.card : ℝ)) := by
  classical
  intro pins
  let L := c₁ / s
  let P := cΓ * s
  have hL : 0 < L := div_pos h₁ hs
  have hP : 0 < P := mul_pos hΓ hs
  have he : (cΓ / c₁) * s ^ 2 = P / L := by
    dsimp [P, L]
    field_simp
  have hratio : (P / L) ^ (1 - θ) * L = P ^ (1 - θ) * L ^ θ := by
    rw [Real.div_rpow hP.le hL.le, Real.rpow_sub hL 1 θ, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hL θ).ne']
  change (∏ i : {i : Fin (r + 1) // i ≠ owner 0},
    if i.val ∈ Set.range owner then P ^ (1 - θ) * L ^ θ else L) = _
  rw [← parentCosts_eq_prod (owner 0) (fun i => i ∈ Set.range owner)
    (P ^ (1 - θ) * L ^ θ) L, he, Real.rpow_mul (div_nonneg hP.le hL.le),
    Real.rpow_natCast, ← hratio, mul_pow]
  have hcard : Fintype.card {i : Fin (r + 1) // i ≠ owner 0} = r :=
    (Fintype.card_congr (finSuccAboveEquiv (owner 0))).symm.trans (Fintype.card_fin r)
  have hp : pins.card ≤ r :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans hcard)
  calc
    _ = ((P / L) ^ (1 - θ)) ^ pins.card * L ^ (pins.card + (r - pins.card)) := by
      rw [pow_add, mul_assoc]
    _ = _ := by rw [Nat.add_sub_of_le hp, mul_comm]

/-- A fresh paired line retains the relative covariance and field-ratio
charge whether its parent pivot is integrated or held fixed by a test. -/
theorem packet9_pairedParentRow_mixedBounds
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (α β : Option (Fin 2)) (l m : JetLeg) (u v : Pt) (rev : Bool)
    (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let p := item5CenteredLegCost (M * s) s α l
    let q := item5CenteredLegCost (M * s) s β m
    let e := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    let L (x : Pt) := if rev then u else u + x
    let R (x : Pt) := if rev then v + x else v
    let G (x : Pt) := sineWickCovariance (Y.toPrimitive.paired j).value α β (l, L x) (m, R x) -
      sineWickCovariance (X.toPrimitive.paired j).value α β (l, L x) (m, R x)
    let row (rate : ℝ) (x : Pt) := ‖G x‖ * jetKernelOneStepLineWeight rate s (L x - R x)
    (Summable (row κ) ∧ (∑' x, row κ x) ≤ e * ((c₁ / s) * p * q)) ∧
      ∀ x, row (θ * κ) x ≤ e * (((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ) := by
  intro s p q e L R G row
  have hsum : Summable (row κ) ∧ (∑' x, row κ x) ≤ e * ((c₁ / s) * p * q) := by
    cases rev
    · exact (X.pairedLine_difference_sum_le_of_shell Y j hX hXY α β l m u v haxes).1
    · exact (X.pairedLine_difference_sum_le_of_shell Y j hX hXY α β l m u v haxes).2
  refine ⟨hsum, fun x => ?_⟩
  let w := jetKernelOneStepLineWeight κ s (L x - R x)
  let z := ‖G x‖
  have hz : 0 ≤ z := norm_nonneg _
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hcost (ax : Option (Fin 2)) (leg : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s ax leg := by
    cases ax <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have he : 0 ≤ e := add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)
  have hP : 0 ≤ (cΓ * s) * p * q := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hΓ hs) (hcost _ _)) (hcost _ _)
  have hL : 0 ≤ (c₁ / s) * p * q := by
    exact mul_nonneg (mul_nonneg (div_nonneg h₁ hs) (hcost _ _)) (hcost _ _)
  have hpoint : z ≤ e * ((cΓ * s) * p * q) :=
    packet9_pairedLine_difference_pointwise X Y j hX hΓ hXY α β (l, L x) (m, R x) haxes
  have hline : z * w ≤ e * ((c₁ / s) * p * q) :=
    (hsum.1.le_tsum x (fun y _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).trans hsum.2
  have hweight : jetKernelOneStepLineWeight (θ * κ) s (L x - R x) = w ^ θ := by
    dsimp only [w, jetKernelOneStepLineWeight]
    rw [← Real.exp_mul]
    congr 1
    ring
  change z * jetKernelOneStepLineWeight (θ * κ) s (L x - R x) ≤ _
  rw [hweight]
  calc
    _ = z ^ (1 - θ) * (z * w) ^ θ := by
      rw [Real.mul_rpow hz hw, ← mul_assoc, ← Real.rpow_add_of_nonneg hz
        (sub_nonneg.mpr hθ') hθ, sub_add_cancel, Real.rpow_one]
    _ ≤ (e * ((cΓ * s) * p * q)) ^ (1 - θ) * (e * ((c₁ / s) * p * q)) ^ θ :=
      mul_le_mul (Real.rpow_le_rpow hz hpoint (sub_nonneg.mpr hθ'))
        (Real.rpow_le_rpow (mul_nonneg hz hw) hline hθ) (Real.rpow_nonneg (mul_nonneg hz hw) _)
        (Real.rpow_nonneg (mul_nonneg he hP) _)
    _ = _ := by
      rw [Real.mul_rpow he hP, Real.mul_rpow he hL, mul_mul_mul_comm,
        ← Real.rpow_add_of_nonneg he (sub_nonneg.mpr hθ') hθ, sub_add_cancel, Real.rpow_one]

/-- The forest integral for a selected fresh line is bounded by the
product of the actual weighted parent lines, with only that slot
replaced by its signed difference. The residual Gram cost is from the
old pairing, as in the original line telescope. -/
theorem packet9_centeredLineBirth_weightedParent_le
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ κWide c₁ cΓ M : ℝ} (hΓ : 0 ≤ cΓ)
    (hg : D.item5ShellControl j g κWide c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none))
    (C' : Matrix (Fin q) (Fin q) ℂ) (i : Fin h.1.val.toList.length) :
    let s := infraredScale D.shell j
    let C : Matrix (Fin q) (Fin q) ℂ := fun b w =>
      sineWickCovariance g.value (α b) (β w) (l b) (m w)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let w k := Real.exp (κ * conditionalRGScaledEdgeLength s (l (bi k)).2 (m (wi k)).2)
    let line (G : Matrix (Fin q) (Fin q) ℂ) k := G (bi k) (wi k)
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t C C' (.inr (.inl i))‖ * (∏ k, w k) ≤
      ((cΓ * s) ^ (q - h.1.val.toList.length) *
        ((∏ b, item5CenteredLegCost (M * s) s (α (contractionResidualBlack h.2.val b))
          (l (contractionResidualBlack h.2.val b)).1) *
         ∏ k, item5CenteredLegCost (M * s) s (β (contractionResidualWhite h.2.val k))
          (m (contractionResidualWhite h.2.val k)).1)) *
      ∏ v, ‖(if key v = i then line C' (key v) - line C (key v)
        else if key v < i then line C' (key v) else line C (key v))‖ * w (key v) := by
  intro s C bi wi w line key
  have hrow := item5_integral_centeredLineBirth_norm_le_of_shell j hg hΓ a h α β l m haxes C' i
  have hweight : 0 ≤ ∏ k, w k := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  refine (mul_le_mul_of_nonneg_right hrow hweight).trans_eq ?_
  change (‖item5ProductMark (line C) (line C') i‖ * _) * (∏ k, w k) = _
  rw [mul_right_comm, mul_comm (‖item5ProductMark (line C) (line C') i‖ * ∏ k, w k),
    weightedProductMark_norm]
  rw [← Equiv.prod_comp key (fun k =>
    ‖(if k = i then line C' k - line C k else if k < i then line C' k else line C k)‖ * w k)]

/-- Sum the fresh residual-entry marks at fixed positions. The remaining
weighted parent lines use the new pairing at every slot. -/
theorem packet9_centeredCofactorBirth_weightedParent_le
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ κWide c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {r q n k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (α β : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, α i = none) ∧ (∀ i, β i = none))
    (hr : k + 1 = q - h.1.val.toList.length) :
    let s := infraredScale D.shell j
    let C (Z : Item5PrescribedExpansion D) : Matrix (Fin q) (Fin q) ℂ := fun b w =>
      sineWickCovariance (Z.toPrimitive.paired j).value (α b) (β w) (l b) (m w)
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let rel := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    let e := finCongr hr
    let B i := contractionResidualBlack h.2.val (e i)
    let W i := contractionResidualWhite h.2.val (e i)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let w i := Real.exp (κ * conditionalRGScaledEdgeLength s (l (bi i)).2 (m (wi i)).2)
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root
    (∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
      ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h t (C X) (C Y) (.inr (.inr (e b, e c)))‖) * (∏ i, w i) ≤
      (((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k *
        ((∏ b, item5CenteredLegCost (M * s) s (α (B b)) (l (B b)).1) *
         ∏ c, item5CenteredLegCost (M * s) s (β (W c)) (m (W c)).1))) *
      ∏ v, ‖C Y (bi (key v)) (wi (key v))‖ * w (key v) := by
  intro s C ζ rel e B W bi wi w key
  have hrow := X.integral_centeredCofactorBirth_sum_le_of_budget Y j hX hY hXY
    hζX hζY hM hΓ a h α β l m haxes hr
  have hweight : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  refine (mul_le_mul_of_nonneg_right hrow hweight).trans_eq ?_
  change (‖∏ i, C Y (bi i) (wi i)‖ * _) * (∏ i, w i) = _
  rw [mul_right_comm, mul_comm (‖∏ i, C Y (bi i) (wi i)‖ * ∏ i, w i),
    norm_prod]
  have hp := Equiv.prod_comp key (fun i => ‖C Y (bi i) (wi i)‖ * w i)
  rw [Finset.prod_mul_distrib] at hp
  simp only [Finset.prod_mul_distrib]
  rw [hp]
  simp only [Finset.prod_mul_distrib, rel, ζ, s, B, W, e, Function.comp_apply]

/-- At each complete inherited scalar address, keep its actual scalar
normalizer and leave the parent-line displacement rows available to the
source tests. The component selection supplies the allowed sine axes. -/
theorem packet9_vacuumParent_inherited_le_relativeRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ κWide c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :
    let q := vacuumPairs d
    let s := infraredScale D.shell j
    let L := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    let row v t :=
      let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v t
      ‖sineWickCovariance (X.paired j).value (wickSineAxis L (B (bi (key v))))
        (wickSineAxis L (W (wi (key v)))) (α (B (bi (key v))), E.1.2) (α (W (wi (key v))), E.2.2)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))
    let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))
    Item5VacuumRootedLabel.parentMass X Y j d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ κ ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal (((cΓ * s) ^ (q - h.1.val.toList.length) *
          ((∏ i, f (contractionResidualBlack h.2.val i)) *
            ∏ i, g (contractionResidualWhite h.2.val i))) *
          ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro q s L α B W bi wi key G row f g
  let pos := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d.family (owner 0)
    d.vacuumPivot).symm (fun i => (z i).1, x)).val
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin q, wickSineAxis L (B i) = none) ∧ (∀ i : Fin q, wickSineAxis L (W i) = none) :=
    (Item5VacuumRootedLabel.parentOrientations_none_of_selected X j d owner z c hc).imp_right
      fun hn => by
        have hL (i) : L i = none := hn i
        exact ⟨fun i => by simp only [wickSineAxis, hL, Option.bind_none],
          fun i => by simp only [wickSineAxis, hL, Option.bind_none]⟩
  let C (g' : JetKernelOneStepPairingData D.p) : Matrix (Fin q) (Fin q) ℂ :=
    fun i k => sineWickCovariance g'.value (wickSineAxis L (B i)) (wickSineAxis L (W k))
      (α (B i), (pos (B i)).2) (α (W k), (pos (W k)).2)
  rw [Item5VacuumRootedLabel.parentMass_eq_integrated]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  change ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    item5WickMarkCovarianceFactor d.family h t (C (X.paired j)) (C (Y.paired j)) (.inl k)‖ * _ ≤ _
  rw [Item5VacuumRootedLabel.norm_integratedChild_eq_bbf]
  have hrow := packet9_centeredChannel_relativeParent_le j hκ hΓ hM hg d.family h (owner 0)
    d.vacuumPivot (fun i => (z i).1) x (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) haxes
  simpa only [C, pos, α, B, W, q, f, g, row, bi, wi, key, G, s, vacuumPairs, wickLineSites, Function.comp_apply,
    jetKernelOneStepSpatialEquiv_symm_occurrence, jetKernelOneStepParentEndpoints,
    jetKernelOneStepParentBlackSlot, jetKernelOneStepParentWhiteSlot] using hrow

/-- Once at least one nonroot child is sourced, the parent-line gain
decays along the restarted scales. The charge for the outgoing
engineering dimension is handled separately from this line gain. -/
theorem packet9_parentLineGain_belowRestart_le
    (D : InfraredShellData) (J l p : ℕ) (hp : 1 ≤ p)
    {θ : ℝ} (hθ : θ ≤ 1 / 8) :
    let d := (1 - θ) * (p : ℝ)
    (infraredScale D (J + l) ^ 2) ^ d ≤
      (infraredScale D J ^ 2) ^ d * (2 : ℝ) ^ (-(7 / 4 : ℝ) * (l : ℝ)) := by
  intro d
  have hld : (7 / 4 : ℝ) ≤ 2 * d := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hh : 7 / 8 ≤ 1 - θ := by linarith
    have hd : (7 / 8 : ℝ) ≤ d := hh.trans (le_mul_of_one_le_right (by linarith) hp')
    linarith
  rw [infraredScale_add_eq, div_pow, Real.div_rpow (sq_nonneg _) (sq_nonneg _),
    ← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_natCast ((2 : ℝ) ^ (l : ℝ)) 2,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sq_nonneg _) _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hl : (0 : ℝ) ≤ l := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hld hl]

end TiltedIsing.Impl.RG.Weak51
end
