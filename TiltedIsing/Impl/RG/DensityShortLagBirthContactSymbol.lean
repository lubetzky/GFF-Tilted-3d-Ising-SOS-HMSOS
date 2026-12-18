-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthContactSum
public import TiltedIsing.Impl.RG.RouteBReferenceMarkedContactAt
import TiltedIsing.Impl.RG.RouteBReferencePlaneContactSign
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.Reference.W4MarkedLabelSum
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

private theorem shortLag_markedLabel_diagonal_zero_eq_contact
    (D : AdaptedInfraredCutoffData) (i : Fin 2) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (M : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (trim : ∀ l, NativePositionTrim (deg l) 1 (dirs l)) (l : I) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    planeLabelTerm D deg col dirs (markedPush deg M) 2 l (jetQuadraticLabels i) 0 =
      -nativePositionContactAmplitude (m := 1) (trim l) nativePositionTrimGeometryP (col l) 1 (M l)
        (nativePositionLocalPairColors (decide (w = 1))) := by
  intro w
  have hTerm {f : ℕ} (β : Fin f → Bool × Bool) (ds : Fin f → List (Fin 2))
      (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (T : NativePositionTrim f 1 ds) :
      planeLabelTerm D (fun _ : Unit => f) (fun _ => β) (fun _ => ds)
        (markedPush (fun _ : Unit => f) (fun _ => U)) 2 () (jetQuadraticLabels i) 0 =
        -nativePositionContactAmplitude (m := 1) T nativePositionTrimGeometryP β 1 U
          (nativePositionLocalPairColors (decide (w = 1))) := by
    by_cases hf : f = 2
    · subst f
      have : IsFiniteMeasure (U.map (fermionRestrict 2 1)).variation :=
        complexMeasure_isFiniteMeasure_variation _
      change planeOutputTerm D β (U.map (fermionRestrict 2 1)) ds
        ![jetBlackLabel i, jetWhiteLabel i] 0 = _
      exact routeB_planeOutputTerm_diagonal_zero_eq_neg_contact D i β ds U T
    · rw [planeLabelTerm_of_deg_ne _ _ _ _ _ _ _ _ _ hf]
      simp only [nativePositionContactAmplitude]
      rw [dite_eq_right (show f ≠ nativePositionLocalWordLabels.degree 1
        (nativePositionLocalPairColors (decide (w = 1))) from hf), neg_zero]
  exact hTerm (col l) (dirs l) (M l) (trim l)

/-- Read a signed untrimmed one-source symbol at the diagonal zero-mode
test by summing the native carry, unary and positive Taylor contacts. -/
theorem shortLag_untrimmedSymbol_diagonal_eq_markedTaylorContact
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (U : NativePositionWords L) (K : JetKernel D.shell.p) (i : Fin 2) :
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j
        (fun k => (packet7C3SeedPhysicalFactor D k : ℂ)) K →
      K.symbol 1 (jetQuadraticLabels i) 0 =
        -(packet7C3SeedPhysicalFactor D 2 : ℂ) *
          nativePositionPlaneMarkedTaylorContact L D g j U
            (nativePositionLocalPairColors (decide (w = 1))) := by
  classical
  intro deg col dirs M w hInv
  let a : ℂ := -(packet7C3SeedPhysicalFactor D 2 : ℂ)
  let β := jetQuadraticLabels i
  let T := nativePositionMarkedUntrimmedTrim L
  have ha : a ≠ 0 := by
    have h : 0 < packet7C3SeedPhysicalFactor D 2 := by
      rw [packet7C3SeedPhysicalFactor_two]
      exact mul_pos (packet7C3PositionScale_pos D) (packet7C3Parameters D).sqrtDisc_pos
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h.ne')
  have hβ : ∑ k, referenceFlavorCharge (β k) = 0 := by fin_cases i <;> decide
  have hLoc := routeB_removedMarkedConstant_hasSum_of_invariant D deg col dirs M T j
    (fun k => (packet7C3SeedPhysicalFactor D k : ℂ)) K hInv β hβ
  let read (l : _) := nativePositionContactAmplitude (m := 1) (T l)
    nativePositionTrimGeometryP (col l) 1 (M l) (nativePositionLocalPairColors (decide (w = 1)))
  have hRead : HasSum read (a⁻¹ * K.symbol 1 β 0) := by
    refine (hLoc.mul_left a⁻¹).congr_fun fun l => ?_
    have hTerm : markedTrimLoc D deg col dirs M T 2 l β = -read l :=
      (markedTrimLoc_eq_planeLabelTerm_zero D deg col dirs M T β l).symm.trans
        (shortLag_markedLabel_diagonal_zero_eq_contact D i deg col dirs M T l)
    rw [hTerm]
    symm
    change a⁻¹ * ((packet7C3SeedPhysicalFactor D 2 : ℂ) * -read l) = read l
    rw [mul_neg, ← neg_mul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hContact := shortLag_markedTaylorContact_eq_of_untrimmedHasSum L D g j U
    (nativePositionLocalPairColors (decide (w = 1))) _ hRead
  change K.symbol 1 β 0 = a * _
  rw [hContact, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
