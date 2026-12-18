-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSectorReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.PositionContactRowsReadout
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Tactic

/-! # Masked read of the depth-zero kinetic Diracs -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On a translation-neutral coordinate the derivative Diracs at depth zero
give the normalized initial local kinetic term. The sign for subtracting
this term is carried by the prepared seed. -/
theorem packet9RouteB_initialKineticAtoms_coord_eq (D : AdaptedInfraredCutoffData) (g : ℂ)
    {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius D) L
      (packet7InitialRadius D / 2 * L) z l) = 1) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c L)).coord u
    let z := nativeStepRatio D g 0
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    (∑ l : NativePositionLocalLabel 0, (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0 *
        nativePositionKineticContacts D g 0 0 l) =
      (nativeDivisor D g 0)⁻¹ ^ (u.card/2) * read K := by
  classical
  intro c P T a read z K
  have hT : 0 < T := Fact.out
  have hc : 0 < c := by
    have : 0 < c/2 := pos_of_mul_pos_left hT hL.le
    linarith
  let ζ := nativeDivisor D g 0
  let C (i : IRPair c L) := read (phi false (irEquiv c L i) * phi true (irEquiv c L i))
  let e : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hSum := nativePositionLocalLabel_sum_kinetic D g 0 (fun l => (T : ℂ)^2 *
    nativeOrdinaryLabelledRetainedRead c L T a read (nativePositionLocalWordLabels.colors 0 l)
      (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0)
  rw [hSum]
  have hR (χ : Bool) (axis : Fin 2) :
      nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 (nativePositionKineticLabel χ axis))
        (fun k => (nativePositionLocalWordLabels.directions 0
          (nativePositionKineticLabel χ axis) k).map ![(1,0),(0,1)]) 0 =
      ∑ i : IRPair c L, (if decide (i.2 = 1) = χ then
        -(a⁻¹^2 * (((T : ℂ)^2)⁻¹)^2) * referenceDensityTorusRawFourierPhase T i.1.val (-(e axis))
        else 0) * C i :=
    nativePositionKineticPairRead_eq c L T hT a u hNeutral χ axis
  have hKin (χ : Bool) (axis : Fin 2) :
      nativePositionKineticContacts D g 0 0 (nativePositionKineticLabel χ axis) =
        ζ⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if χ then 1 else -1)) := by
    change (if (1 : Fin 2) = 1 ∧ nativePositionLocalPairColors χ =
      nativePositionLocalPairColors (nativePositionLocalPairColors χ 0).1 then _ else 0) = _
    exact ite_eq_left ⟨rfl, rfl⟩
  have hQuad : read K = ((L : ℂ)^2)⁻¹ * ∑ i : IRPair c L,
      -((0 + ((adaptedMode L i.1.1).1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
        ((adaptedMode L i.1.1).2 : ℂ) * (-z * ((i.2 : ℤ) : ℂ) * P.sqrtDisc)) * C i) := by
    simp only [K, localQuadratic, map_smul, smul_eq_mul, map_sum]
    congr 1
    rw [← Finset.sum_coe_sort (irModes c L), ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, phiMode, dite_eq_left i.1.2, phi, gen_anticomm (phiIdx _ true), map_neg]
    ring
  have ha : a⁻¹ ^ 2 = (((c/2)^3 * P.sqrtDisc : ℝ) : ℂ) := by
    simp only [a, inv_inv, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt (mul_nonneg (pow_nonneg (by linarith) _) P.sqrtDisc_pos.le)]
  simp only [hR, hKin, hQuad, Fintype.sum_bool, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC := coord_phiPair_rescale (irDim c L) u ζ⁻¹ (irEquiv c L i)
  change ζ⁻¹ ^ (u.card/2) * C i = ζ⁻¹ * C i at hC
  obtain ⟨⟨n, hn⟩, w⟩ := i
  simp only [ζ] at hC
  generalize C (⟨n, hn⟩, w) = Ci at hC ⊢
  rw [show ∀ A B : ℂ, (nativeDivisor D g 0)⁻¹ ^ (u.card/2) * (A * -(B * Ci)) =
    -(A*B) * ((nativeDivisor D g 0)⁻¹ ^ (u.card/2) * Ci) from fun A B => by ring, hC]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rcases Int.units_eq_one_or w with rfl | rfl <;>
  simp only [decide_true, (by decide : decide ((-1 : ℤˣ) = 1) = false), ite_true, ite_false, Bool.true_eq_false,
    Bool.false_eq_true, referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, adaptedMode, e,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero,
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, ha, T] <;>
  push_cast <;>
  field_simp <;>
  (try simp only [ζ]) <;>
  ring_nf <;>
  (try simp only [Complex.I_sq]) <;>
  ring

/-- A coordinate fixed by the initial receiving mask reads the derivative
atoms as the centered kinetic subtraction of the actual UV restart. -/
theorem packet9RouteB_initialKineticAtoms_masked_coord_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hNeutral : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius D) L
      (packet7InitialRadius D / 2 * L) x l) = 1)
    (hMask : ∀ X, (basis _).coord u
      (nativeReceivingLowModeProjection (packet7InitialRadius D) L 0 X) = (basis _).coord u X) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c L)).coord u
    let z := nativeStepRatio D g 0
    (∑ l : NativePositionLocalLabel 0,
      read (nativeSuccessorPairedJetWord (m := 0) c L T a (nativePositionLocalWordLabels.colors 0 l)
        (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)))) =
      -((nativeDivisor D g 0)⁻¹ ^ (u.card/2) * read (nativeCenteredKinetic P c L 0 z)) := by
  intro c P T a read z
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hc : 0 < c := by
    have hT : 0 < c/2*L := Fact.out
    linarith [pos_of_mul_pos_left hT hL.le]
  have hMask' (X : Alg (irDim c L)) :
      read (nativeReceivingLowModeProjection c L 0 X) = read X := hMask X
  have hLocal : read K = read (nativeCenteredKinetic P c L 0 z) := by
    have he := congrArg read (masked_localKinetic_eq P hc L 0 z)
    simpa only [← nativeReceivingLowModeProjection_eq, hMask'] using he
  rw [Finset.sum_congr rfl (fun l _ => nativePositionLocalAtom_coord c L T a u hNeutral 0 l _)]
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [← hLocal]
  exact congrArg Neg.neg (packet9RouteB_initialKineticAtoms_coord_eq D g hL u hNeutral)

/-- The derivative Diracs replace the two interpolated kinetic words in
the canonical depth-zero read on the same translation-neutral, masked
coordinate. This includes coordinates outside field degree two. -/
theorem packet9RouteB_initialKineticAtoms_replace_centeredWords
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hNeutral : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius D) L
      (packet7InitialRadius D / 2 * L) x l) = 1)
    (hMask : ∀ X, (basis _).coord u
      (nativeReceivingLowModeProjection (packet7InitialRadius D) L 0 X) = (basis _).coord u X) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c L)).coord u
    let z := nativeStepRatio D g 0
    (∑ l : NativePositionLocalLabel 0,
      read (nativeSuccessorPairedJetWord (m := 0) c L T a (nativePositionLocalWordLabels.colors 0 l)
        (nativePositionLocalWordLabels.directions 0 l)
        (VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)))) =
      ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T a (fun i : Fin 2 => (decide (w = 1), i = 0))
        ((-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient P (c/2) T 0 z a w)) := by
  classical
  intro c P T a read z
  let μ := nativeCenteredC3KineticCoefficient P (c/2) T 0 z a
  let β (w : ℤˣ) (i : Fin 2) : Bool × Bool := (decide (w = 1),i = 0)
  have hT : 0 < T := Fact.out
  have hs : 0 < c/2 := pos_of_mul_pos_left hT hL.le
  have ha : a ≠ 0 := inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos hs _) P.sqrtDisc_pos)).ne')
  have hPair (w : ℤˣ) :
      read (nativeCenteredPairedWord c L T a (β w) (μ w)) =
        ∫ᵛ x, read (ExteriorAlgebra.ιMulti ℂ 2
          (fun i => packet7C3RetainedPositionProbe c L T a (β w i) (x (.inl i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ w)] := by
    let F (v : Finset (Fin (4 * irDim c L))) :=
      ∫ᵛ x, (basis _).coord v (ExteriorAlgebra.ιMulti ℂ 2
        (fun i => packet7C3RetainedPositionProbe c L T a (β w i) (x (.inl i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ w)]
    change (basis (irDim c L)).repr (∑ v, F v • basis (irDim c L) v) u = F u
    rw [(basis (irDim c L)).repr_sum_self F]
  have hRestored : read (nativeCenteredKinetic P c L 0 z) =
      ∑ w, read (nativeCenteredPairedWord c L T a (β w) (μ w)) := by
    exact (nativeCenteredKinetic_coord_eq_restoredPairings P (show c = 2*(c/2) by ring)
      hs hL 0 z a ha u).trans (Finset.sum_congr rfl fun w _ => (hPair w).symm)
  have hScaled (w : ℤˣ) :
      read (nativeCenteredPairedWord c L T a (β w) ((-(1+z)⁻¹) • μ w)) =
        (-(1+z)⁻¹) * read (nativeCenteredPairedWord c L T a (β w) (μ w)) := by
    letI : IsFiniteMeasure (μ w).variation := pinnedKineticCoefficient_finite ..
    rw [nativeCenteredPairedWord_smul, map_smul, smul_eq_mul]
  rw [packet9RouteB_initialKineticAtoms_masked_coord_eq D g hL u hNeutral hMask]
  change -((nativeDivisor D g 0)⁻¹ ^ (u.card/2) * read (nativeCenteredKinetic P c L 0 z)) =
    ∑ w, read (nativeCenteredPairedWord c L T a (β w) ((-(1+z)⁻¹) • μ w))
  simp_rw [hScaled]
  rw [← Finset.mul_sum, ← hRestored, nativeDivisor_eq_one_add_stepRatio]
  by_cases hu : 2 = u.card
  · simp [← hu, z]
  · have hZero : read (nativeCenteredKinetic P c L 0 z) = 0 := by
      rw [hRestored]
      exact Finset.sum_eq_zero fun w _ => by
        dsimp only [read]
        rw [nativeCenteredPairedWord_coord, dite_eq_right hu]
    simp [hZero]

end TiltedIsing.Impl.Reference.Packet7R1
