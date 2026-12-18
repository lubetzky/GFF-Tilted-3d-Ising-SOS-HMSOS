-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusLift
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRootedFibre
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFibreMass
import Mathlib.Tactic

/-! # Common input labels and scalar prefactors for the physical ultraviolet rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Reindex the planar Boolean labels by the physical torus labels.
A free input has one label, and an interaction retains both labels.
The equality applies to dependent history sums after their input data
have been matched. Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalLabel_sum_eq
    {r : ℕ} (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    {A : Type*} [AddCommMonoid A] (f : (Fin (r + 1) → FirstSourceCombinedInput) → A) :
    (∑ b : {b : Fin (r + 1) → Bool // ∀ v e, p v = Sum.inr e → b v = false},
      f (fun v => (p v).combined (b.val v))) =
    ∑ b : (∀ v, HmsosSampledUVLabel (p v)), f (fun v => hmsosSampledUVLabelInput (p v) (b v)) := by
  symm
  apply Fintype.sum_equiv (sampledUVRegularLabelEquiv p)
  intro b
  exact congrArg f (funext fun v => (sampledUVRegularLabelEquiv_combined p b v).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The bare planar and torus products transport with their common
connected factorial. The centered source increment stays outside this
transport so that each planar period lift keeps its own source value.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalBarePrefactors_transport
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (hmsosSampledUVSourceChart (p v)).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let chart v := hmsosSampledUVSourceChart (p v)
    let patch v := (firstTreeCanonicalInputData L M (chart v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (chart v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let phase v := hmsosSampledUVSourceWordPhase L M (p v)
    let bare v := (p v).elim (firstTreeCanonicalInputCoefficient Q w y)
      (fun e => rgPlanarBerezinEdgeCoefficient w y (torusFirstStepSourceEdge e))
    let connected := ((r + 1).factorial : ℂ)⁻¹
    let torus := connected * ∏ v, phase v * (bare v / (K v).det)
    let plane := connected * ∏ v, phase v * (hmsosSampledUVPlanarBase Q w (p v) /
      (selectedPatchMatrix (patch v) w).det)
    torus * hmsosSampledUVSlotProduct L M chart y = plane := by
  intro chart patch ST K phase bare connected torus plane
  change (connected * _) * _ = connected * _
  rw [mul_assoc, hmsosSampledUVBarePrefactors_transport Q hT w y hy₀ hy₁ hy₂ L M p hi hsmall]

/-- Sum a matched estimate in the all-output norm over the physical
input labels. Each labelled estimate keeps the connected factorial
and pays the same marked incidence. The source occurrence gives one
rooted leg, and transporting the supports leaves no volume cost.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalFibreMass_le_of_labelledCoordinates
    {P X Y O : Type*} {r : ℕ} (p : Fin (r + 1) → P)
    (support : P → Finset X) (e : X ≃ Y)
    (edge : Y → Y → ℝ≥0∞) (activity : P → ℝ≥0∞)
    (B : Fin (r + 1) → Type*) [∀ v, Fintype (B v)]
    (cost : ∀ v, B v → ℝ≥0∞)
    (hcost : ∀ v, (∑ b, cost v b) ≤ activity (p v))
    (outputs : Finset O) (weight : O → ℝ≥0∞)
    (torus plane : O → ℂ) (torusLabel planeLabel : (∀ v, B v) → O → ℂ)
    (hT : ∀ U ∈ outputs, torus U = ∑ b, torusLabel b U)
    (hP : ∀ U ∈ outputs, plane U = ∑ b, planeLabel b U)
    (gain I : ℝ≥0∞) (leg : X → ℝ≥0∞)
    (hleg : 1 ≤ ∑ v, ∑ x ∈ support (p v), leg x)
    (hlabel : ∀ b, (∑ U ∈ outputs, weight U *
      ENNReal.ofReal ‖torusLabel b U - planeLabel b U‖) ≤ gain *
      (I * firstTreePatternTupleWeight (fun v => (support (p v)).image e)
        (fun v => cost v (b v)) edge id / ((r + 1).factorial : ℝ≥0∞))) :
    (∑ U ∈ outputs, weight U * ENNReal.ofReal ‖torus U - plane U‖) ≤ gain *
      ((I * firstTreePatternTupleWeight support activity (fun x y => edge (e x) (e y)) p *
        ∑ v, ∑ x ∈ support (p v), leg x) / ((r + 1).factorial : ℝ≥0∞)) := by
  let supp v := (support (p v)).image e
  let pull x y := edge (e x) (e y)
  let mass (b : ∀ v, B v) := firstTreePatternTupleWeight supp (fun v => cost v (b v)) edge id
  have hmass : (∑ b, mass b) ≤ firstTreePatternTupleWeight support activity pull p := by
    unfold mass firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    simp only [id_eq, supp, pull, firstTreeSupportEdge_image]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro tree _
    rw [← Finset.sum_mul, ← Fintype.prod_sum cost]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun v _ => hcost v)) bot_le
  let legs := ∑ v, ∑ x ∈ support (p v), leg x
  have hmul : I * (∑ b, mass b) ≤ I * firstTreePatternTupleWeight support activity pull p * legs :=
    (mul_le_mul_of_nonneg_left hmass bot_le).trans (le_mul_of_one_le_right bot_le hleg)
  calc
    _ ≤ ∑ U ∈ outputs, ∑ b, weight U * ENNReal.ofReal ‖torusLabel b U - planeLabel b U‖ := by
      apply Finset.sum_le_sum
      intro U hU
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ bot_le
      rw [hT U hU, hP U hU, ← Finset.sum_sub_distrib,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = ∑ b, ∑ U ∈ outputs, weight U * ENNReal.ofReal ‖torusLabel b U - planeLabel b U‖ :=
      Finset.sum_comm
    _ ≤ ∑ b, gain * (I * mass b / ((r + 1).factorial : ℝ≥0∞)) :=
      Finset.sum_le_sum fun b _ => hlabel b
    _ = gain * ((I * ∑ b, mass b) / ((r + 1).factorial : ℝ≥0∞)) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right hmul _) bot_le

end TiltedIsing.Impl.Transfer

end
