-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredMass
import TiltedIsing.Impl.Reference.NativeSeedProbeMass

/-! # Restoring the local source in the signed native read -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

universe u

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock MeasureTheory

private theorem sourceUnitAtomWord_mul
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (q : ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let atom (z : ℂ) := nativeSuccessorPairedJetWord c L T a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) z)
    atom (q * nativeSourceUnitAtomAmplitude D g j) = q • nativeSourceUnit D g w L j := by
  intro c T a atom
  have hUnit : atom (nativeSourceUnitAtomAmplitude D g j) = nativeSourceUnit D g w L j :=
    nativeSourceUnitAtomWord_eq D g w hL j
  have hAtom (z : ℂ) : atom z = (z * a⁻¹^2 * ((L : ℂ)/T)^2) •
      localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) :=
    nativeSuccessorPairedJetWord_markedPairAtom c L T hL.ne' a w z
  change atom (q * nativeSourceUnitAtomAmplitude D g j) = _
  rw [← hUnit]
  change _ = q • atom (nativeSourceUnitAtomAmplitude D g j)
  simp only [hAtom, smul_smul, mul_assoc]

/-- Appending the actual outgoing marked atom to any representation
of the centered native transfer reads the full next insertion. -/
theorem routeB_nativeCalibratedSucc_hasSum_of_remainder
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)]
    {ι : Type*} (words : ι → Alg (irDim (packet7InitialRadius D) L))
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let b := nativeFiniteDensity D g w L (j+1) * nativeSourceUnitAtomAmplitude D g (j+1)
    let atom := nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) b)
    (∀ Z, read (Q Z) = read Z) →
    HasSum (fun l => read (words l))
      (read (Q (nativeReceivingRemainder D g w L j (nativeCalibratedInsertion D g w L j)))) →
    HasSum (Sum.elim (fun l => read (words l)) (fun _ : Unit => read atom))
      (read (Q (nativeCalibratedInsertion D g w L (j+1)))) := by
  intro c T Q a b atom hMask h
  let rem := nativeReceivingRemainder D g w L j (nativeCalibratedInsertion D g w L j)
  have hAtom : atom = nativeFiniteDensity D g w L (j+1) • nativeSourceUnit D g w L (j+1) :=
    sourceUnitAtomWord_mul D g w (j+1) hL _
  have hContact : HasSum (fun _ : Unit => read atom) (read (Q atom)) := by
    rw [hMask]
    exact hasSum_unique _
  have hSum : HasSum (Sum.elim (fun l => read (words l)) (fun _ : Unit => read atom))
      (read (Q rem) + read (Q atom)) := HasSum.sum h hContact
  have hRestored : rem + atom = nativeCalibratedInsertion D g w L (j+1) :=
    calc
      rem + atom = rem + nativeFiniteDensity D g w L (j+1) • nativeSourceUnit D g w L (j+1) :=
        congrArg (rem + ·) hAtom
      _ = _ := routeB_nativeCalibratedInsertion_succ_eq_remainder_add_contact D g w j L
  have hAdd : read (Q (rem + atom)) = read (Q rem) + read (Q atom) := by
    rw [map_add, map_add]
  rwa [← hAdd, hRestored] at hSum

/-- The finite-period family used in the restored comparison reads
the full native successor on the outgoing mask. -/
theorem routeB_nativeRestoredWords_hasSum_of_centered
    {I : Fin 2 → Type u} (A : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords A)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let χ := decide (w = 1)
    let B := nativeSeedLabels A χ
    let S := nativePositionSumWordLabels A B
    let b := nativeFiniteDensity D g w L (j+1) * nativeSourceUnitAtomAmplitude D g (j+1)
    let V := nativePositionSumWords U (nativeSeedWords A χ 0 b)
    (∀ Z, read (Q Z) = read Z) →
    HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (A.colors 1 l) (A.directions 1 l) (U 1 l)))
      (read (Q (nativeReceivingRemainder D g w L j (nativeCalibratedInsertion D g w L j)))) →
    HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (S.colors 1 l) (S.directions 1 l) (V 1 l)))
      (read (Q (nativeCalibratedInsertion D g w L (j+1)))) := by
  intro c T Q a χ B S b V hMask h
  let : Unique (nativeSeedIndex (I 0) 1) := inferInstanceAs (Unique PUnit)
  let E := Equiv.sumCongr (Equiv.refl (I 1)) (Equiv.ofUnique (nativeSeedIndex (I 0) 1) Unit)
  have hSum := routeB_nativeCalibratedSucc_hasSum_of_remainder D g w j hL
    (fun l => nativeSuccessorPairedJetWord c L T a (A.colors 1 l) (A.directions 1 l) (U 1 l)) read hMask h
  refine (E.hasSum_iff.mpr hSum).congr_fun ?_
  rintro (l | l) <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
