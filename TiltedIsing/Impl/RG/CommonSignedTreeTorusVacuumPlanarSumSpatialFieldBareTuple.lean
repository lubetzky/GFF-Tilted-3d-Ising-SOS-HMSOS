-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowPartition
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumContactCoefficient
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowPartition
import Mathlib.Tactic

/-! # Finite planar field tuples on their original retained slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The field coordinate of an original site tuple uses the literal
BBF entry on each of its labelled histories. The emission map acts on
the original site generator and can include both masks and the
absorption reciprocal. -/
theorem vacuumPlanarWindow_fieldCumulant_eq_histories
    {n d k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (loc : HexVertex → Fin n) (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (I : Finset (Fin (2*d))) :
    let word := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel word
    let M := C.submatrix (loc ∘ label) (loc ∘ label)
    let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
    (monomialBasis d).coord I (gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (LinearMap.id.prod emit) (vacuumPlanarWindowInput loc amp (P i)))) =
      (∏ i, amp (P i)) * ∑' h : PhysicalFieldBarePlanarHistory P d,
        torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
          (fun l => !(label l).2) id id (wave ∘ label) I h := by
  intro word label M wave
  let J := ExteriorAlgebra.map (LinearMap.id.prod emit)
  let q := firstTreeInputWordFamily word
  let colour i := !(label i).2
  let co (x : HexVertex) := if x.2 then whiteVector (loc x) else blackVector (loc x)
  let vec (x : HexVertex) : GeneratorSpace n × GeneratorSpace d := (co x, wave x)
  have hv : firstTreeOriginalFastVectors colour (loc ∘ label) (loc ∘ label) +
      (fun i => (0, (wave ∘ label) i)) = vec ∘ label := by
    funext i
    cases h : (label i).2 <;> simp [firstTreeOriginalFastVectors, colour, vec, co, Function.comp_def, h]
  have hvec (i : Fin (k+1)) :
      J (vacuumPlanarWindowInput loc amp (P i)) = amp (P i) • q.insertion (vec ∘ label) i := by
    rw [vacuumPlanarWindowInput_eq_pairWord, map_smul, map_list_prod, List.map_map,
      firstTreeInputWordFamily_insertion word vec i]
    apply congrArg (amp (P i) • ·)
    apply congrArg List.prod
    apply List.map_congr_left
    intro x _
    exact ExteriorAlgebra.map_apply_ι _ _
  change (monomialBasis d).coord I (gaussianCovarianceJointCumulant C
    (fun i => J (vacuumPlanarWindowInput loc amp (P i)))) = _
  simp_rw [hvec]
  rw [← hv, torusFirstStep_cumulantCoordinate_eq_bbfSum,
    torusFirstStep_bbfCoordinateSum_eq_tsum]
  · rfl
  · exact firstTreeInputWordFamily_even word (vacuumPlanar_word_even P)

/-- The two independently labelled derivatives of a finite original
tuple act on its amplitudes alone. The connected factorial and the
source factorial each occur once, with the complete signed emitted
word carrying the same covariance and BBF history. -/
theorem vacuumPlanarWindow_fieldTuple_twoReadout_eq_allocatedHistories
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    {n d k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (loc : HexVertex → Fin n) (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d))) :
    let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
    let word := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel word
    let M := C.submatrix (loc ∘ label) (loc ∘ label)
    let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
    let H (h : PhysicalFieldBarePlanarHistory P d) :=
      torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
        (fun l => !(label l).2) id id (wave ∘ label) I h
    let F (A : Fin 2 → ℂ) := ((k+1).factorial : ℂ)⁻¹ *
      (monomialBasis d).coord I (gaussianCovarianceJointCumulant C (fun i =>
        ExteriorAlgebra.map (LinearMap.id.prod emit)
          (vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ w e A) (P i))))
    (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 F 0 v =
      ∑ owner : Fin 2 → Fin (k+1), ∑' h : PhysicalFieldBarePlanarHistory P d,
        (2 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i,
          vacuumPlanarAllocatedAmplitude D β ξ w (P i) (sourceAllocatedDirections owner e i)) * H h := by
  classical
  intro v word label M wave H F
  let amp (i : Fin (k+1)) := fun A => vacuumPlanarWindowAmplitude D β ξ w e A (P i)
  let c := ((k+1).factorial : ℂ)⁻¹ * ∑' h, H h
  have han (i : Fin (k+1)) : AnalyticAt ℂ (amp i) 0 :=
    vacuumPlanarWindowAmplitude_analyticAt D β ξ w e (P i) 0
  have hprod : AnalyticAt ℂ (fun A => ∏ i, amp i A) 0 :=
    Finset.univ.analyticAt_fun_prod (fun i _ => han i)
  have he : F = fun A => c • ∏ i, amp i A := by
    funext A
    unfold F
    rw [vacuumPlanarWindow_fieldCumulant_eq_histories]
    change ((k+1).factorial : ℂ)⁻¹ * ((∏ i, amp i A) * ∑' h, H h) = c * ∏ i, amp i A
    unfold c
    ring
  rw [he, iteratedFDeriv_const_smul_apply' hprod.contDiffAt, smul_apply, smul_eq_mul,
    iteratedFDeriv_prod_eq_sourceAllocations amp han 2 v]
  have hall (owner : Fin 2 → Fin (k+1)) (i : Fin (k+1)) :
      sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (amp i) 0 =
        vacuumPlanarAllocatedAmplitude D β ξ w (P i) (sourceAllocatedDirections owner e i) := by
    rw [vacuumPlanar_allocatedDirections_map owner i v, vacuumPlanar_allocatedDirections_map owner i e]
    exact vacuumPlanarWindowAmplitude_directional_zero_eq_allocated D β ξ w e (P i)
      (sourceAllocatedDirections owner id i)
  simp only [hall, Finset.mul_sum, tsum_mul_left]
  apply Finset.sum_congr rfl
  intro owner _
  unfold c
  ring

/-- A site-window entry with the full-plane absorbed pairings and
waves is the original cutoff-one field history. The slot label is
used in the covariance and in the emitted vector before any label
assignment is summed. -/
theorem vacuumPlanarWindow_fieldEntry_eq_cutoffOne
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {k n : ℕ} (e : Fin 2 → CoefficientRgEdge) (owner : Fin 2 → Fin (k+1))
    (u : VacuumPlanarTuple T e owner) (h : PhysicalFieldBarePlanarHistory u.val.1 G.modes)
    (I : Finset (Fin (2*G.modes))) (loc : HexVertex → Fin n) (site : Fin n → HexCoord)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes) :
    let word := vacuumBarePlanarWords u.val.1
    let label := firstTreeInputSlotLabel word
    let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
    let C : Matrix (Fin n) (Fin n) ℂ := fun i j =>
      physicalVacuumNativeLatticeRow S.family S.member O 1 (site i - site j)
    (∀ i, site (loc (label i)) = torusFirstStepModeCoordinates (label i).1) →
    (∀ i, wave (label i) = physicalFieldBarePlanarRetainedWave G S O 1 (label i)) →
    let marks := vacuumLiftedSourceEdge T e u.val.2
    let amp i := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 i)
      (sourceAllocatedDirections owner marks i)
    (2 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i, amp i) *
      torusFirstStepBBFCoordinateEntry (C.submatrix (loc ∘ label) (loc ∘ label))
        (firstTreeInputWordFamily word) (fun l => !(label l).2) id id (wave ∘ label) I h =
      physicalFieldBarePlanarCutoffRow D β ξ w G S O e owner u h 1 I := by
  intro word label wave C hSite hWave marks amp
  have hC : C.submatrix (loc ∘ label) (loc ∘ label) =
      fun i j => physicalVacuumNativeLatticeRow S.family S.member O 1
        (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label j).1) := by
    ext i j
    exact congrArg (physicalVacuumNativeLatticeRow S.family S.member O 1)
      (congrArg₂ Sub.sub (hSite i) (hSite j))
  rw [hC, show wave ∘ label = physicalFieldBarePlanarRetainedWave G S O 1 ∘ label from funext hWave]
  rfl

/-- The outgoing assignment factor at the two supported field
degrees fits the same scale budget, with one inverse square root of
the scale per emitted slot. The complete finite assignment sum is
already included in the factorial. -/
theorem vacuumPlanarWindow_fieldEmittedMass_le_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (h : ∀ i, ‖physicalTorusUVJetFactor G S O 1 i - 1‖ ≤ 1/2)
    {t : ℕ} (p : Fin t → HexVertex) (I : Finset (Fin (2*G.modes))) :
    let v := physicalFieldBarePlanarRetainedWave G S O 1 ∘ p
    (∑ label : Fin t → Fin (2*G.modes), ‖(∏ j, v j (label j)) *
      (monomialBasis G.modes).coord I
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))‖) ≤
      (I.card.factorial : ℝ) * (2 / Real.sqrt s)^I.card := by
  intro v
  have hN : (1 : ℝ) ≤ Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
    exact_mod_cast Fintype.card_pos
  have hSqrt := Real.sqrt_le_sqrt (hs₁.trans hN)
  exact (physicalFieldBarePlanar_emittedMass_le_of_reserve G S O 1 p I h).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.mpr hs) hSqrt) _) (by positivity))

end TiltedIsing.Impl.RG.Packet3

