-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
public import TiltedIsing.Impl.RG.RouteBReferenceAdmissibilityLaws
public import TiltedIsing.Impl.RG.RouteBReferenceUVSourcePermutation

/-! # Assemble the reference-side Item 5 admissibility at fixed prices -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

/-- The UV permutation law and the priced endpoint and shell caps give
H₂ on the restored run in the selected Item 5 units. -/
theorem routeBRestoredInitialOrdinaryQuartic_referenceRows_of_endpoint_and_table
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hPerm : ∀ f m hf χ α (π : Equiv.Perm (Fin m)) r,
      V f m hf (χ ∘ π) α r = (V f m hf χ α r).map
        (fun x => x ∘ (Equiv.refl (Fin f)).sumCongr π))
    {κ d ρ Cend c₁ cΓ Cz Cs δ : ℝ} :
    let D := physicalKernelChart A false
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    (∀ k, 1 + routeBReferenceIncoming G g k ≠ 0) →
    item5EndpointMass (Item5Expansion.positiveWords X.initial) κ d s ρ ≤ ENNReal.ofReal Cend →
    wickJoinedNormAt X.ordinary κ d s ≤ ENNReal.ofReal δ →
    (∀ j, ‖(X.history j).1‖ ≤ δ ∧ ‖(X.history j).2‖ ≤ Cz * δ^2 ∧
      ‖X.outgoing j‖ ≤ Cz * δ^2 ∧ (∀ e v u, ‖X.source j e v u‖ ≤ Cs) ∧
      D.item5ShellControl j (X.oldPair j) κ c₁ cΓ 1) →
    Packet8RouteBReferenceRowsAt X c₁ cΓ ρ Cend Cz Cs κ d δ := by
  intro D G s W X hRatio hEnd hOrd hShell
  obtain ⟨h₀, hLaw, hTrans⟩ :=
    routeBRestoredInitialOrdinaryQuartic_initialLaws_of_orderSupport A b g c V hfin hV hRatio
  have hW f m hf χ α π := routeBReferenceUVMeasure_sourcePermute_of_orders
    G g V f m hf χ α π (hfin f m hf χ α) (hfin f m hf (χ ∘ π) α) (hPerm f m hf χ α π)
  have hSym := routeBReferencePhaseZeroSource_sourceSymmetry_of_measures G b g (-c) W hW
  have hSymX : KernelChart.sourceSymmetry X.initial := by
    intro m e π
    funext f a x
    have hRow := congrFun (congrFun (congrFun (hSym m e π) f) a) x
    simp only [X, routeBRestoreInitialOrdinaryQuartic, routeBOrientedTaylorRun,
      packet8RouteBReferencePhaseZeroTaylorRun, routeBTaylorSeed, packet8RouteBReferencePhaseZeroRun,
      List.length_cons, List.length_ofFn, sourceRGRawNormalize]
    rw [hRow]
  intro J
  refine ⟨h₀, hOrd, hLaw, hSymX, hTrans, hEnd, ?_⟩
  intro j _
  simpa only [zero_mul, Real.rpow_zero, mul_one] using hShell j

end TiltedIsing.Impl.RG.Packet3
