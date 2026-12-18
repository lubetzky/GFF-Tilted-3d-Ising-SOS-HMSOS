-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackInvariant
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingJoinedDiagonal
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredReceivingSuccessor

/-! # The restored diagonal and its singleton consumer on one reference run -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The receiving induction uses a marked marginal with a finite sampled norm,
exact support, the signed native symbol and the literal source translation sum. -/
@[expose] def RouteBRestoredMarkedMarginalAt (A : AdaptedInfraredCutoffData)
    (X : Item5PrimitivePrefix (physicalKernelChart A false)) (g κ ρ : ℝ)
    (c : Fin 2 → ℂ) (e : Fin 3) (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (j : ℕ) : Prop :=
  let D := physicalNativeShellChart A
  ∃ J : JetKernel D.shell.p,
    J.FiniteAt κ ρ (infraredScale D.shell j) ∧ J.ReferenceFlavorNeutral ∧
    J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
    (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)] n α x)
      (J.value n α x)) ∧ RouteBRestoredMarkedTrackSymbol D g c V j J

/-- The compact seed and the matched receiving step give the literal consumer
diagonal on a single reference run, including edges away from the origin. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_of_matchedReceiving
    (A : AdaptedInfraredCutoffData) (b g κ ρ : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hF : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c F hfin)).toPrimitive
    let M (j : ℕ) (e : Fin 3) := RouteBRestoredMarkedMarginalAt A X g κ ρ (c e) e V j
    let diag (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :=
      X.bilinearRead j e i i = c e.2 i * (nativeDivisor D g (j+1) *
        packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))
    (∀ e, M 0 e) →
    (∀ j e, M j e → (∀ i, diag j (0,e) i) ∧ M (j+1) e) →
    ∀ k e i, X.bilinearRead k e i i =
      c e.2 i * (nativeDivisor D g (k+1) *
        packet7C3Density D g (k+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i))) := by
  intro D X M diag hZero hStep k e i
  have hM (j : ℕ) : M j e.2 := by
    induction j with
    | zero => exact hZero e.2
    | succ j ih => exact (hStep j e.2 ih).2
  exact (X.bilinearRead_diagonal_eq_origin_of_covariant k
    (routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
      A b g c F hfin hF hRatio k) e i).trans ((hStep k e.2 (hM k)).1 i)

/-- The matched receiving diagonal supplies the prescribed singleton restore
on the same reference run. -/
theorem routeBRestoredInitialOrdinaryQuartic_singleton_local_of_matchedReceiving
    (A : AdaptedInfraredCutoffData) (b g κ ρ : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hF : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalNativeShellChart A
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c F hfin)
    let M (j : ℕ) (e : Fin 3) := RouteBRestoredMarkedMarginalAt A X.toPrimitive g κ ρ (c e) e V j
    (∀ e, M 0 e) →
    (∀ j e, M j e →
      (∀ i, X.toPrimitive.bilinearRead j (0,e) i i = c e i * (nativeDivisor D g (j+1) *
        packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))) ∧ M (j+1) e) →
    ∀ k e i j, X.source (k+1) e i j =
      (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e i j := by
  intro D X M hZero hStep k e i j
  have hDiag := routeBRestoredInitialOrdinaryQuartic_diagonal_of_matchedReceiving
    A b g κ ρ c F hfin V hF hRatio hZero hStep k e i
  exact routeBRestoredInitialOrdinaryQuartic_singleton_local_of_diagonalRead
    A b g c F hfin hF hRatio k e i j (fun h => h ▸ hDiag)

end TiltedIsing.Impl.RG.Packet3
