-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneRooted
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
import Mathlib.Tactic

/-! # Degree-weighted absolute unary plane residuals at an incident site -/

public section
namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

private theorem uvPlaneChoice_card_le_choose {N : ℕ} (k : ℕ) (colour : Fin N → Bool) :
    Fintype.card {s : TorusFirstStepBBFChoice colour //
      firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = k} ≤ N.choose k := by
  classical
  let I := {s : TorusFirstStepBBFChoice colour //
    firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = k}
  let C := (Finset.univ : Finset (Fin N)).powersetCard k
  let f (s : I) : C := ⟨s.val.valᶜ, by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    let e : {i : Fin N // firstTreeChoiceRole colour s.val.val i = .external} ≃ ↥(s.val.valᶜ) :=
      Equiv.subtypeEquivRight fun i => by
        simp only [Finset.mem_compl, firstTreeChoiceRole]
        by_cases hi : i ∈ s.val.val <;> cases hc : colour i <;> simp [hi]
    exact ((Fintype.card_coe _).symm.trans (Fintype.card_congr e).symm).trans s.property⟩
  have h : Function.Injective f := by
    intro s t hst
    have he : s.val.valᶜ = t.val.valᶜ := congrArg Subtype.val hst
    exact Subtype.ext (Subtype.ext (compl_injective he))
  change Fintype.card I ≤ N.choose k
  refine (Fintype.card_le_of_injective f h).trans_eq ?_
  rw [Fintype.card_coe]
  change ((Finset.univ : Finset (Fin N)).powersetCard k).card = N.choose k
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A unary plane history of specified emitted degree with the outgoing
positions collected. The original choice and residual history stay labelled. -/
abbrev PlaneUnaryHistoryAt (P : TorusFirstTreesPlanarInput) (k : ℕ) :=
  let words := vacuumBarePlanarWords (fun _ : Fin 1 => P)
  let colour j := !(firstTreeInputSlotLabel words j).2
  {h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P) 1 //
    firstTreeRoleCount (firstTreeChoiceRole colour h.1.val) .external = k ∧
      ∀ i, h.2.2.2 i = 0}

/-- The plane fibre is determined by its balanced choice. Its count
spends no reserve on the outgoing position window. -/
theorem planeUnaryHistoryAt_card_le (P : TorusFirstTreesPlanarInput) (k : ℕ) :
    Fintype.card (PlaneUnaryHistoryAt P k) ≤ (2 * P.edges.card).choose k := by
  let words := vacuumBarePlanarWords (fun _ : Fin 1 => P)
  let colour j := !(firstTreeInputSlotLabel words j).2
  let e (h : PlaneUnaryHistoryAt P k) :
      {s : TorusFirstStepBBFChoice colour //
        firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = k} :=
    ⟨h.val.1, h.property.1⟩
  have hslots : Fintype.card (FirstTreeInputSlot words) = 2 * P.edges.card := by
    change Fintype.card (Σ i : Fin 1, Fin (words i).length) = _
    rw [Fintype.card_sigma]
    simp [Fintype.card_fin, words, vacuumBarePlanarWords, List.length_flatMap, Nat.mul_comm]
  rw [← hslots]
  refine (Fintype.card_le_of_injective e ?_).trans (uvPlaneChoice_card_le_choose k colour)
  rintro ⟨⟨c, t, k, u⟩, hu⟩ ⟨⟨c', t', k', u'⟩, hu'⟩ he
  have hc : c = c' := congrArg Subtype.val he
  subst c'
  have htEmpty (s : {S // S ∈ wickSpanningTrees (V := Fin 1)}) : s.val = ∅ :=
    Finset.card_eq_zero.mp (by simpa using wickSpanningTrees_card s.property)
  have ht : t = t' := Subtype.ext ((htEmpty t).trans (htEmpty t').symm)
  subst t'
  have hlen : t.val.toList.length = 0 := by rw [Finset.length_toList, htEmpty t, Finset.card_empty]
  have hk : k = k' := by
    apply Subtype.ext
    let m := firstTreeRoleCount (firstTreeChoiceRole colour c.val) .fastBlack
    change (k.val : ContractionHistory m t.val.toList.length) = k'.val
    let noMarks : Subsingleton (ContractionHistory m t.val.toList.length) := by
      rw [hlen]
      exact inferInstanceAs (Subsingleton Unit)
    exact Subsingleton.elim _ _
  subst k'
  have hU : u = u' := funext fun i => (hu.2 i).trans (hu'.2 i).symm
  subst u'
  rfl

private theorem planeUnaryHistoryAt_radius_le (P : TorusFirstTreesPlanarInput) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ Finset.range (2 * P.edges.card + 1), t ^ k * (Fintype.card (PlaneUnaryHistoryAt P k) : ℝ)) ≤
      Real.exp (t * (2 * P.edges.card : ℕ)) := by
  let n := 2 * P.edges.card
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), t ^ k * (n.choose k : ℝ) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast planeUnaryHistoryAt_card_le P k) (pow_nonneg ht k)
    _ = (t + 1) ^ n := by simp [add_pow]
    _ ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The physical residual determinant and its original primitive amplitude
are charged to the two split patch activities with an exponential cost in
the emitted degree. -/
theorem uvUnaryPlane_residualMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    {n k : ℕ} (P : TorusFirstTreesPlanarInput) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P) n)
    (h₆ : firstTreeRoleCount (firstTreeChoiceRole
      (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P)) l).2)
      h.1.val) .external = k)
    (hdet : ∀ tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      ‖(selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det‖ ≠ 0) :
    let word := vacuumBarePlanarWords (fun _ : Fin 1 => P)
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.1.property)
    let H : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun l k =>
      physicalVacuumNativeLatticeRow S.family S.member O 0
        (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property l)).1 -
          torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property k)).1)
    ENNReal.ofReal (‖vacuumPlanarAllocatedAmplitude D β ξ K.weights P []‖ *
      ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val H‖) ≤
      ENNReal.ofReal (Real.exp (k : ℝ)) *
        ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag P := by
  intro word label role f H
  by_cases hP : P.isRight
  · have hz : vacuumPlanarAllocatedAmplitude D β ξ K.weights P [] = 0 := by
      cases P
      · cases hP
      · rfl
    simp only [hz, norm_zero, zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  · let R := ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val H‖
    let patch tag := (vacuumPlanarInputPatch L M tag P).2.2
    let coeff tag := vacuumPlanarSplitCoefficient Q K.weights tag P
    let det tag := ‖(selectedPatchMatrix (patch tag) K.weights).det‖
    let cost tag := vacuumPlanarPatchGramCost (u := u) (M := m) (patch tag) K.weights B
    have h₆' : firstTreeRoleCount role .external = k := h₆
    have hexp : ((firstTreeRoleCount role .external : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) = (k : ℝ) := by
      rw [h₆']
      norm_num
    have hcap (tag : Bool) : R * det tag ≤ cost tag * Real.exp (k : ℝ) := by
      have Hcap :
          R * (∏ v : Fin 1, det tag) ≤
            (∏ v : Fin 1, cost tag) *
              Real.exp (((firstTreeRoleCount role .external : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ)) :=
        physicalFieldBarePlanar_residual_mul_patchDet_le_of_localMass
          S.family S.member O 0 K hK u W B hGram L M (fun _ => tag) (fun _ : Fin 1 => P)
          m hm hlocal hmass h
      rwa [Fin.prod_univ_one, Fin.prod_univ_one, hexp] at Hcap
    have hcharge : ∀ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag P =
        ENNReal.ofReal (coeff tag / det tag * cost tag) := fun tag => by
      unfold vacuumPlanarSplitActivity
      rw [ite_eq_right hP, one_mul]
    simp only [hcharge]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights P []) (norm_nonneg _))).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
    · apply Finset.sum_le_sum
      intro tag _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      change coeff tag * R ≤ Real.exp (k : ℝ) * (coeff tag / det tag * cost tag)
      by_cases hz : coeff tag = 0
      · simp [hz]
      · have hd : 0 < det tag := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hdet tag hz))
        calc
          coeff tag * R = (coeff tag / det tag) * (R * det tag) := by field_simp
          _ ≤ (coeff tag / det tag) * (cost tag * Real.exp (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hcap tag)
              (div_nonneg (vacuumPlanarSplitCoefficient_nonneg Q K.weights tag P) hd.le)
          _ = _ := by ring
    · exact fun tag _ => mul_nonneg (vacuumPlanarSplitCoefficient_nonneg Q K.weights tag P) (norm_nonneg _)

private theorem planeUnaryHistoryAt_weightedMass_le (P : TorusFirstTreesPlanarInput) (mass : (k : ℕ) → PlaneUnaryHistoryAt P k → ℝ≥0∞) (A : ℝ≥0∞) (hx : ∀ k z, mass k z ≤ ENNReal.ofReal (Real.exp (k : ℝ)) * A) {t : ℝ} (ht : 0 ≤ t) :
    (∑ k ∈ Finset.range (2 * P.edges.card + 1), ∑ z : PlaneUnaryHistoryAt P k,
      ENNReal.ofReal (t ^ k) * mass k z) ≤
       ENNReal.ofReal (Real.exp ((t * Real.exp 1) * (2 * P.edges.card : ℕ))) * A := by
  classical
  let D := Finset.range (2 * P.edges.card + 1)
  let v := t * Real.exp 1
  have hv : 0 ≤ v := mul_nonneg ht (Real.exp_nonneg _)
  have he (k : ℕ) : ENNReal.ofReal (t ^ k) * ENNReal.ofReal (Real.exp (k : ℝ)) = ENNReal.ofReal (v^k) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg ht k), show v^k = t^k * (Real.exp 1)^k by exact mul_pow .., ← Real.exp_nat_mul]; simp
  calc
    _ ≤ ∑ k ∈ D, ∑ _z : PlaneUnaryHistoryAt P k, ENNReal.ofReal (v^k) * A := by
      apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro z _
      simpa only [← mul_assoc, he] using mul_le_mul_of_nonneg_left (hx k z) (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (t^k))
    _ = ENNReal.ofReal (∑ k ∈ D, v^k * (Fintype.card (PlaneUnaryHistoryAt P k) : ℝ)) * A := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hv _) (Nat.cast_nonneg _)), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (pow_nonneg hv _), ENNReal.ofReal_natCast]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (planeUnaryHistoryAt_radius_le P hv)) bot_le

/-- The absolute primitive amplitude times the residual determinant on
one collected plane history. The kernel is evaluated at the original
labelled fast slots. -/
@[expose] noncomputable def uvUnaryPlaneResidualMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) (fast : Pt → ℂ)
    (P : TorusFirstTreesPlanarInput) {k : ℕ} (z : PlaneUnaryHistoryAt P k) : ℝ≥0∞ :=
  let h := z.val
  let word := vacuumBarePlanarWords (fun _ : Fin 1 => P)
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.1.property)
  let H : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun l k =>
    fast
      (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property l)).1 -
        torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property k)).1)
  ENNReal.ofReal (‖vacuumPlanarAllocatedAmplitude D β ξ weights P []‖ *
    ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val H‖)

/-- Sum the individual unary residual norms at one plane primitive over
all emitted degrees. The binomial count fits in the patch size reserve. -/
theorem uvUnaryPlane_residualBudget_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    (P : TorusFirstTreesPlanarInput)
    (hdet : ∀ tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      ‖(selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det‖ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let mass (k : ℕ) (z : PlaneUnaryHistoryAt P k) :=
      uvUnaryPlaneResidualMass D β ξ K.weights
        (physicalVacuumNativeLatticeRow S.family S.member O 0) P z
    (∑ k ∈ Finset.range (2 * P.edges.card + 1), ∑ z : PlaneUnaryHistoryAt P k,
      ENNReal.ofReal (t ^ k) * mass k z) ≤
       ENNReal.ofReal (Real.exp ((t * Real.exp 1) * (2 * P.edges.card : ℕ))) *
       ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag P := by
  intro mass
  apply planeUnaryHistoryAt_weightedMass_le P mass _ _ ht
  intro k z
  exact uvUnaryPlane_residualMass_le_of_patchGram Q S O K hK u W B hGram L M hm hlocal hmass P z.val z.property.1 hdet

/-- Sum the individual plane histories incident to one support vertex,
using the same reserved activity on every emitted degree. -/
theorem uvUnaryPlane_incidentResidualBudget_of_siteCap
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    (hdet : ∀ (P : TorusFirstTreesPlanarInput) tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      ‖(selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det‖ ≠ 0) {t δ : ℝ} (ht : 0 ≤ t) (hδ : t * Real.exp 1 ≤ δ) (x : HexVertex) (budget : ℝ≥0∞)
    (hsite : (∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then
      ENNReal.ofReal (Real.exp ((2 * δ) * (P.edges.card : ℝ))) *
        (∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag P) else 0) ≤ budget) :
    let mass (P : TorusFirstTreesPlanarInput) (k : ℕ) (z : PlaneUnaryHistoryAt P k) :=
      uvUnaryPlaneResidualMass D β ξ K.weights
        (physicalVacuumNativeLatticeRow S.family S.member O 0) P z
    (∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then
      (∑ k ∈ Finset.range (2 * P.edges.card + 1), ∑ z : PlaneUnaryHistoryAt P k,
        ENNReal.ofReal (t ^ k) * mass P k z) else 0) ≤ budget := by
  classical
  intro mass
  apply le_trans _ hsite
  apply ENNReal.tsum_le_tsum
  intro P
  by_cases hx : x ∈ P.support
  · rw [ite_eq_left hx, ite_eq_left hx]
    refine (uvUnaryPlane_residualBudget_le_of_patchGram Q S O K hK u W B hGram L M hm hlocal hmass P (hdet P) ht).trans ?_
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      _ = (t * Real.exp 1) * (2 * (P.edges.card : ℝ)) := by ring
      _ ≤ δ * (2 * (P.edges.card : ℝ)) := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = _ := by ring
  · simp only [ite_eq_right hx, le_refl]

end TiltedIsing.Impl.RG.Packet3
