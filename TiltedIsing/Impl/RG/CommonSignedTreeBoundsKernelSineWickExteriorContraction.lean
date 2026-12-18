-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickOrderedContraction
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior

import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
import Mathlib.Tactic

/-! # Exterior reassembly on the original sine contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- Translating the ordered coefficient to a new pin introduces its
original Fermi character. It is retained in the signed average. -/
theorem wickSineOrderedContraction_translate
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    jetKernelOneStepNormalizedContraction d g.value (jetKernelOneStepMaskedInput d mask K)
      α (fun i => x i + t) =
    jetKernelOneStepNormalizedContraction d g.value (jetKernelOneStepMaskedInput d mask K) α x *
      renormalizedLatticeCharacter (jetWordMomentum p α) t := by
  let phase : JetLeg → ℂ := fun l => renormalizedLatticeCharacter
    (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
  have hK (i : Fin (r + 1)) (α : Fin (d.words i).length → JetLeg)
      (x : Fin (d.words i).length → Pt) :
      jetKernelOneStepMaskedInput d mask K i α (fun j => x j + t) =
        jetKernelOneStepMaskedInput d mask K i α x * ∏ j, phase (α j) := by
    rw [jetKernelOneStepMaskedInput_translate]
    simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_translate d heven g.value t phase
    (g.translate t) (g.phase t) _ hK]
  simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
  ring

/-- The actual exterior-projected one-step coefficient is the signed
average of complete-label coefficients anchored at its actual retained
occurrences. The sibling factorial belongs outside this average. -/
theorem oneStepMaskedContraction_rescaled_eq_sineCompleteCoefficients_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g : JetKernelOneStepPairingData p} {κ η b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hη : 0 ≤ η) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt η b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length) (heven : ∀ i, Even (d.words i).length)
    (hn : 2 ≤ n + 1)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    ((JetKernel.oneStepMaskedContraction g d hn heven mask K).rescaleJets s).value (n + 1) α x.val =
      jetKernelOneStepDatumNormalization d *
        ((n + 1).factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)),
          let u := jetKernelOneStepAnchoredPerm π (α, x)
          let phase := renormalizedLatticeCharacter (jetWordMomentum p u.1) (x.val (π 0))
          (Equiv.Perm.sign π : ℂ) * phase *
            ∑ h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
              ∑ a : Fin (q + q) → JetLeg,
                wickSineCompleteCoefficient d h g s mask K (Fin.append a u.1) u.2 := by
  change (s : ℂ) ^ jetWordOrder α *
    (JetKernel.oneStepMaskedContraction g d hn heven mask K).value (n + 1) α x.val = _
  rw [JetKernel.oneStepMaskedContraction_value, jetKernelOneStepAlternatingContraction,
    jetKernelOneStepAlternating]
  conv_lhs => simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  let u := jetKernelOneStepAnchoredPerm π (α, x)
  let phase := renormalizedLatticeCharacter (jetWordMomentum p u.1) (x.val (π 0))
  let A a x := jetKernelOneStepNormalizedContraction d g.value (jetKernelOneStepMaskedInput d mask K) a x
  let c₀ := jetKernelOneStepDatumNormalization d
  let fac := ((n + 1).factorial : ℂ)⁻¹
  let sign := (Equiv.Perm.sign π : ℂ)
  let C := ∑ h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
    ∑ a : Fin (q + q) → JetLeg, wickSineCompleteCoefficient d h g s mask K (Fin.append a u.1) u.2
  have hsites : (fun i => u.2.val i + x.val (π 0)) = x.val ∘ π := by
    funext i
    exact sub_add_cancel _ _
  have hphase : A (α ∘ π) (x.val ∘ π) = A u.1 u.2.val * phase := by
    rw [← hsites]
    exact wickSineOrderedContraction_translate g d heven mask K u.1 u.2.val (x.val (π 0))
  have horder : jetWordOrder u.1 = jetWordOrder α :=
    Equiv.sum_comp π (fun i => (α i).2.order)
  have hcoef : (s : ℂ) ^ jetWordOrder α * A u.1 u.2.val = c₀ * C := by
    rw [← horder]
    exact contraction_eq_sum_sineCompleteCoefficient_of_finiteAt d S mask K hη hb hK hdeg heven
      root pivot hpin u.1 u.2
  change (s : ℂ) ^ jetWordOrder α * (fac * (sign * A (α ∘ π) (x.val ∘ π))) =
    (c₀ * fac) * (sign * phase * C)
  rw [hphase]
  calc
    _ = ((s : ℂ) ^ jetWordOrder α * A u.1 u.2.val) * (fac * (sign * phase)) := by ac_rfl
    _ = _ := by rw [hcoef]; ac_rfl

end TiltedIsing.Impl.RG.Packet3
