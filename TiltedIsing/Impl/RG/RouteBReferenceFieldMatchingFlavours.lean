-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedMatchingFlavours

/-! # Flavour fibres of a matching with a fixed retained word -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Only the fast occurrences are tested by the covariance. Once the
retained labels are fixed, a surviving placement lies in the full
routed slot fibre for the flavours read at its white occurrences. -/
theorem routeB_fieldMatching_tsum_eq_flavours_of_summable
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {I : Type*} {q f : ℕ} (σ : Equiv.Perm (Fin q)) (α : Fin f → Fin 4)
    (z : I → Fin (q+q+f) → JetLeg × Pt)
    (hRet : ∀ y i, (z y (Fin.natAdd (q+q) i)).1.1 = α i) (test : I → ℂ) :
    let row (y : I) := test y *
      gaussianMomentCoefficient
        (jetKernelOneStepCovariance (sourceRGShellPairing D K).value (z y ∘ Fin.castAdd f)) σ
    Summable (fun y => ‖row y‖) →
      (∑' y, row y) = ∑ ω : Fin q → Fin 2,
        ∑' y : {y : I // ∀ l, (z y l).1.1 = routedSlotLabels σ ω α l}, row y.val := by
  intro row hRow
  rw [vacuumRootedMatching_tsum_eq_flavours D K σ (fun y => z y ∘ Fin.castAdd f) test hRow]
  apply Finset.sum_congr rfl
  intro ω _
  have hVac (t : Fin (q+q)) :
      routedSlotLabels σ ω Fin.elim0 t = Fin.append
        (fun e => jetBlackLabel (ω (σ.symm e))) (fun e => jetWhiteLabel (ω e)) t :=
    Fin.append_left _ _ t
  have hP (y : I) :
      (∀ l : Fin (q+q), (z y (Fin.castAdd f l)).1.1 = routedSlotLabels σ ω Fin.elim0 l) ↔
        (∀ l, (z y l).1.1 = routedSlotLabels σ ω α l) := by
    constructor
    · intro h l
      refine Fin.addCases (fun t => ?_) (fun i => ?_) l
      · rw [routedSlotLabels, Fin.append_left, ← hVac]
        exact h t
      · simpa only [routedSlotLabels, Fin.append_right] using hRet y i
    · intro h t
      rw [hVac]
      simpa only [routedSlotLabels, Fin.append_left] using h (Fin.castAdd f t)
  exact (Equiv.subtypeEquivRight hP).tsum_eq (fun y => row y.val)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
