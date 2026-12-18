-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickNormalization

import Mathlib.Tactic

/-! # Finite local refinements of the actual incoming addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Finite components of each old-unit address at positive depth. The
quartic, kinetic subtraction, old-local kernel and remainder occur in
the order of the actual nested insertions. -/
@[expose] def sineAddressComponents {I : Type} : Unit ⊕ Unit ⊕ Unit ⊕ I → Type
  | .inl _ => Unit
  | .inr (.inl _) => Fin 2 × Fin 2
  | .inr (.inr (.inl _)) => Fin 2 ⊕ (Fin 2 × Fin 2)
  | .inr (.inr (.inr _)) => Unit

@[expose] instance sineAddressComponentsFintype {I : Type} (i : Unit ⊕ Unit ⊕ Unit ⊕ I) :
    Fintype (sineAddressComponents i) := by
  rcases i with i | i | i | i
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (Fin 2 × Fin 2))
  · exact inferInstanceAs (Fintype (Fin 2 ⊕ (Fin 2 × Fin 2)))
  · exact inferInstanceAs (Fintype Unit)

/-- The kernel at one finite component of an incoming sine address. -/
@[expose] noncomputable def KernelChart.sineInputComponent (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) :
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) → sineAddressComponents i → JetKernel D.p :=
  let c := (H (Fin.last (j + 1))).1
  let z := KernelChart.z H
  let s := infraredScale D.shell (j + 1)
  fun i => match i with
  | .inl _ => fun _ => jetLocalQuartic D.p ((1 + z) ^ 2 * c.2.2)
  | .inr (.inl _) => fun wa =>
      (sineSlope D.p wa.1 wa.2).smul (-(z * D.unitJet wa.1 wa.2))
  | .inr (.inr (.inl _)) => fun a => match a with
      | .inl w => jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)
      | .inr wa => (sineSlope D.p wa.1 wa.2).smul (c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2)
  | .inr (.inr (.inr i)) => fun _ => R.term i

/-- Identify the term at each actual positive-depth incoming address
with its finite component sum. The remainder addresses carry one
component each and their original initial tags. -/
theorem KernelChart.oldUnitSineInput_value_eq_sum (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (n : ℕ) (a : Fin n → JetLeg)
    (x : Fin n → Pt) :
    let z := KernelChart.z H
    let t := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) z).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize (1 + z)⁻¹)
    D.oldUnitRootInput H (R.insert (D.oldLocal H)) = t ∧
      ∀ i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix,
        (t.term i).value n a x = ∑ u : sineAddressComponents i,
          (D.sineInputComponent H R i u).value n a x := by
  intro z t
  constructor
  · unfold KernelChart.oldUnitRootInput
    rw [ite_eq_right (Nat.succ_ne_zero j)]
  · intro i
    rcases i with i | i | i | i
    · let c := (H (Fin.last (j + 1))).1.2.2
      change ((jetLocalQuartic D.p c).normalize (1 + z)⁻¹).value n a x =
        ∑ _ : Unit, (jetLocalQuartic D.p ((1 + z) ^ 2 * c)).value n a x
      rw [Fintype.sum_unique, oldUnitQuartic_eq]
    · exact D.kin_sub_sine_value hD (j + 1) z n a x
    · let c := (H (Fin.last (j + 1))).1
      let s := infraredScale D.shell (j + 1)
      change (D.oldLocal H).value n a x = ∑ u : Fin 2 ⊕ (Fin 2 × Fin 2),
        (match u with
        | .inl w => jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)
        | .inr wa => (sineSlope D.p wa.1 wa.2).smul
            (c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2)).value n a x
      rw [Fintype.sum_sum_type]
      exact D.oldLocal_sine_value hD H n a x
    · change (R.term i).value n a x = ∑ _ : Unit, (R.term i).value n a x
      rw [Fintype.sum_unique]

/-- At a complete occurrence label, the color mask and the jet rescaling
act on each component independently. The product expansion runs over
one finite component choice for every child occurrence of the actual row. -/
theorem KernelChart.wickRow_oldUnitSineInput_eq_sum (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
    (z : Fin (q + q + n) → JetLeg × Pt) (s : ℝ)
    (G : Matrix (Fin q) (Fin q) ℂ) :
    let ζ := 1 + KernelChart.z H
    let t := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
    let W (K : Fin (r + 1) → JetKernel D.p) :=
      jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) z *
          renormalizedVertexBBFChannel d G h.1.val h.2.val
    W (fun i => t.term (a i)) =
      ∑ u : (i : Fin (r + 1)) → sineAddressComponents (a i),
        W (fun i => D.sineInputComponent H R (a i) (u i)) := by
  classical
  intro ζ t W
  have hi (i : Fin (r + 1)) (l : Fin (d.words i).length → JetLeg)
      (x : Fin (d.words i).length → Pt) :
      jetKernelOneStepMaskedInput d mask (fun k => (t.term (a k)).rescaleJets s) i l x =
        ∑ u : sineAddressComponents (a i), jetKernelOneStepMaskedInput d mask
          (fun _ => (D.sineInputComponent H R (a i) u).rescaleJets s) i l x := by
    by_cases hl : mask i l
    · simp only [jetKernelOneStepMaskedInput, ite_eq_left hl, JetKernel.rescaleJets]
      rw [← Finset.mul_sum]
      exact congrArg ((s : ℂ) ^ jetWordOrder l * ·)
        ((D.oldUnitSineInput_value_eq_sum hD H R _ l x).2 (a i))
    · simp [jetKernelOneStepMaskedInput, hl]
  dsimp only [W, jetKernelOneStepInputProduct]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [hi]
  exact Fintype.prod_sum _

end TiltedIsing.Impl.RG.Packet3
