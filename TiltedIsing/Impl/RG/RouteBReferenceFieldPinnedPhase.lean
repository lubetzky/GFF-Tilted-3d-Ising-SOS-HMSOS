-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceExactMatchingIntegral

/-! # Retained Fourier characters in rooted matching coordinates -/

public section

open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem fieldPinned_character (p : ℝ × ℝ) (x : Fin 2 → ℤ) :
    Complex.exp (referenceLatticeFourierPairing (referenceWickCenterMomentum p) x) =
      renormalizedLatticeCharacter p (x 0,x 1) := by
  rw [← referenceWickAngularMomentum_character, referenceWickAngularMomentum_center]

private theorem fieldPinned_symbol_as_characters {f : ℕ} (α : Fin f → Fin 4)
    (u : Fin f → ℝ × ℝ) (x : Fin f → Fin 2 → ℤ) :
    jetSymbolPhase α u (fun i => (x i 0,x i 1)) =
      ∏ i, Complex.exp (referenceLatticeFourierPairing
        (referenceWickCenterMomentum (jetLabelSign (α i) • u i)) (x i)) := by
  unfold jetSymbolPhase
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [fieldPinned_character]
  unfold renormalizedLatticeCharacter
  congr 1
  simp [sourceMomentumDot, momentumPairing, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, rgIntegerDisplacement, mul_add, mul_assoc]

/-- After the child Fermi characters are restored, the absolute
retained-field test has exactly the center charge in the lattice loop
integral. The remaining field phases act on the child offsets. The
ordered source factors are retained with their own allocated centers. -/
theorem routeB_fieldPinnedPhase_eq_loopPhase
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (σ : Equiv.Perm (Fin q)) (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (x : Fin r → Fin 2 → ℤ)
    (offset : Fin f → Fin 2 → ℤ) (owner : Fin m → Fin r)
    (η : Fin m → ℝ × ℝ) (s : Fin m → Fin 2 → ℤ) :
    let ret (i : Fin f) := A.owner (Fin.natAdd (q+q) i)
    let F v := jetWordMomentum p (fun j =>
      (routedSlotLabels σ w α ((A.words v).get j), JetMultiIndex.zero))
    let abs i := offset i + x (ret i)
    let sourcePhase := ∏ l, o4WardSamplingPhase (η l)
      (rgIntegerDisplacement (x (owner l) 0 + s l 0, x (owner l) 1 + s l 1))
    (∏ v, renormalizedLatticeCharacter (F v) (x v 0,x v 1)) *
      jetSymbolPhase α u (fun i => (abs i 0,abs i 1)) * sourcePhase =
        (Complex.exp (∑ v, referenceLatticeFourierPairing (A.wickCenterCharges σ p w α u v) (x v)) *
          ∏ l, Complex.exp (referenceLatticeFourierPairing
            (referenceWickCenterMomentum (η l)) (x (owner l) + s l))) *
          jetSymbolPhase α u (fun i => (offset i 0,offset i 1)) := by
  intro ret F abs sourcePhase
  have hFermi :
      (∏ v, renormalizedLatticeCharacter (F v) (x v 0,x v 1)) =
        Complex.exp (∑ v, referenceLatticeFourierPairing (referenceWickCenterMomentum (F v)) (x v)) := by
    simp only [Complex.exp_sum, fieldPinned_character]
  have hCharge (v : Fin r) :
      referenceWickCenterMomentum (F v) +
          (∑ i, if ret i = v then referenceWickCenterMomentum (jetLabelSign (α i) • u i) else 0) =
        A.wickCenterCharges σ p w α u v := by
    rw [GaussianOccurrenceFamily.wickCenterCharges, referenceWickCenterMomentum_add,
      referenceWickCenterMomentum_sum]
    change (referenceWickCenterMomentum (F v) + _) = (referenceWickCenterMomentum (F v) + _)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (if ret i = v then _ else _) =
      referenceWickCenterMomentum (if ret i = v then _ else _)
    split <;> simp [referenceWickCenterMomentum_zero]
  have hSource : sourcePhase = ∏ l, Complex.exp
      (referenceLatticeFourierPairing (referenceWickCenterMomentum (η l)) (x (owner l) + s l)) := by
    apply Finset.prod_congr rfl
    intro l _
    rw [fieldPinned_character]
    rfl
  have hRet := routeB_allocatedSource_phase referenceLatticeFourierPairing
    (fun v => referenceWickCenterMomentum (F v)) ret
    (fun i => referenceWickCenterMomentum (jetLabelSign (α i) • u i)) offset x
  simp only [hCharge] at hRet
  rw [hFermi, hSource, fieldPinned_symbol_as_characters, fieldPinned_symbol_as_characters]
  simp only [abs, add_comm (offset _)]
  rw [hRet]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
