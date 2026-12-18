-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFibreSum
public import TiltedIsing.Impl.Reference.PlaneDatumSymbol
import Mathlib.Tactic

/-! # The symbol of the canonical contraction of a datum as a sum over label tuples

Step (b4-datum). For the selected chart and an input kernel `V` satisfying the plane
leaf invariant, the symbol of the canonical contraction `JetKernel.oneStepColorContraction` of one
selection datum `Dd` with the input `V` at every vertex is the sum over the tuples of labels of the
lattice terms `datumTerm` summed over the slot permutations
(`oneStepColorContraction_symbol_hasSum_datumTerm`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The colour mask of a datum is the restriction of the label mask of `latticeDatumMask`. -/
theorem datum_mask_eq {r : ℕ} (Dd : JetKernelOneStepColorDatum (r + 1)) :
    Dd.mask = fun v a => latticeDatumMask Dd v (fun k => (a (Fin.cast (Dd.length v).symm k)).1) := by
  funext v a
  apply propext
  unfold JetKernelOneStepColorDatum.mask latticeDatumMask
  constructor
  · intro h y
    simpa using h (Fin.cast (Dd.length v).symm y)
  · intro h k
    simpa using h (Fin.cast (Dd.length v) k)

section Branch

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The symbol of the canonical contraction of one datum, with the input `V` at every vertex
satisfying the plane leaf invariant, is the sum over the tuples of labels of the lattice terms
summed over the slot permutations. -/
theorem oneStepColorContraction_symbol_hasSum_datumTerm (hz : ‖z j‖ < 1)
    {r m : ℕ} (Dd : JetKernelOneStepColorDatum (r + 1))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I => ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
        datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u Dd πin)
      ((JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) := by
  by_cases hext : Dd.external = m + 2
  · subst hg
    letI : Nonempty (Fin (r + 1)) := ⟨⟨0, Dd.arity_pos⟩⟩
    have h := oneStepMaskedContraction_symbol_hasSum_labels B i z j deg col dirs U hz
      (r := r + 1) (q := Dd.pairs) hext.symm Dd.family Dd.nonconstant
      (fun v => (congrArg Even (Dd.length v)).mpr (Dd.even v)) Dd.degree Dd.length
      (fun _ => V) (latticeDatumMask Dd) S hκ hρ (fun _ => hV) (fun _ => hExact) c
      (fun _ => hInv) hsize α u huA hcons
    have hmask := datum_mask_eq Dd
    unfold JetKernel.oneStepColorContraction
    rw [hmask]
    convert h using 1
    case e'_6 => rfl
    funext ℓ
    unfold datumTerm
    simp only [dite_eq_left hext]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  · have h0 : ∀ ℓ : Fin (r + 1) → I,
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
          datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u Dd πin = 0 := fun ℓ =>
      Finset.sum_eq_zero fun πin _ => by
        unfold datumTerm
        rw [dite_eq_right hext]
    have hs0 : (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u
        = 0 := by
      letI : Nonempty (Fin (r + 1)) := ⟨⟨0, Dd.arity_pos⟩⟩
      unfold JetKernel.oneStepColorContraction
      exact oneStepMaskedContraction_symbol_eq_zero_of_ne _ Dd.family Dd.nonconstant _ _ _
        (fun hh => hext hh.symm) α u
    simp only [h0, hs0]
    exact hasSum_zero

end Branch

end TiltedIsing.Impl.Reference.Packet7R1
