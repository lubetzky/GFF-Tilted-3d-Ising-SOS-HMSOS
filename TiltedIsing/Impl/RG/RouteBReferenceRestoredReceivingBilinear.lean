-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # The conserving bilinear receiving test of the restored reference run -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Summing the positions of the singleton preserves its flavour support
at every prepared depth of the restored run. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroTransfer_neutral_of_marginal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hGuard : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (j : ℕ) (e : Fin 3) (J : JetKernel (physicalKernelChart A false).p) :
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x)) →
    J.ReferenceFlavorNeutral := by
  intro X hJ n a x hCharge
  have hZero (t : Pt) : X.sourcePrepared j [(selectedPatchFourierCoord t,e)] n a x = 0 :=
    routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport A b g c V hfin hV hGuard
      j [(selectedPatchFourierCoord t,e)] n a x hCharge
  exact (hJ n a x).unique (hasSum_zero.congr_fun hZero)

/-- On the restored run, the diagonal comparison at the previous shell
cancels the local correction on every supported bilinear receiving test. -/
theorem routeBRestoredInitialOrdinaryQuartic_sourcePrepared_succ_symbol_of_diagonalRead_and_mass
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
        (j : ℕ) (e : CoefficientRgEdge) (i t : Fin 2) (q : Fin 2 → ℝ × ℝ),
        let X := (routeBRestoreInitialOrdinaryQuartic A g
          (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
        let K := orderedField (X.paired j) (X.sourcePrepared j) [e]
        let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel t]
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ r, V f m hf χ α r = 0) →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        (i = t → X.bilinearRead j e i t = c e.2 i *
          (nativeDivisor D g (j+1) *
            packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))) →
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
        (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
        sourceBilinearSymbol a (bilinear e (X.sourcePrepared (j+1) [e]) a) q =
          (1 + (X.history (j+1)).2)⁻¹ * sourceBilinearSymbol a (bilinear e K a) q := by
  intro D
  obtain ⟨κ₀, hκ₀, hSymbol⟩ := Item5PrimitivePrefix.routeB_singleton_symbol_of_mass A
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκCap b g c V hfin j e i t q X K a hV hGuard hDiag hMass hq
  have hLift (B : SourceBilinearKernel) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
      (π : Equiv.Perm (Fin 2)) :
      liftBilinear e (sourceBilinearAlternating B) 2 (l ∘ π) (x ∘ π) =
        (π.sign : ℂ) * liftBilinear e (sourceBilinearAlternating B) 2 l x :=
    sourceBilinearAlternating_comp B (Prod.fst ∘ l) (Prod.snd ∘ l)
      (fun k => x k - anchor e) π
  have hAlt (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
      X.sourcePrepared j [e] 2 (l ∘ π) (x ∘ π) =
        (π.sign : ℂ) * X.sourcePrepared j [e] 2 l x := by
    cases j with
    | zero =>
      rw [X.sourcePrepared_zero_eq_endpoint rfl]
      exact ((packet8RouteBReferencePhaseZeroTaylorRun_initial_law A b g (-c) V hfin)
        (e, []) 2 l x).1 π
    | succ j =>
      let H := orderedField (X.paired j) (X.sourcePrepared j) [e]
      let ζ := 1 + (X.history (j+1)).2
      let S := X.source (j+1) e
      let C := physicalKernelChart A false
      have hR (β : Fin 2 → JetLeg) (y : Fin 2 → Pt) :
          C.sourceR (j+1) e H 2 β y =
            liftBilinear e (sourceBilinearAlternating (fun l' =>
              @sourceBilinearSpatialRemainder C.sampler C.shell (j+1) (bilinear e H l')))
                2 β y := by
        simp [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub,
          liftBilinear, sourceRGRawSector, bilinear]
      change ζ⁻¹ ^ (2 / 2 : ℕ) * C.sourceR (j+1) e H 2 (l ∘ π) (x ∘ π) +
          sourceLocal e S 2 (l ∘ π) (x ∘ π) =
        (π.sign : ℂ) * (ζ⁻¹ ^ (2 / 2 : ℕ) * C.sourceR (j+1) e H 2 l x + sourceLocal e S 2 l x)
      rw [hR, hR, hLift]
      unfold sourceLocal
      rw [hLift]
      ring
  have hK (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
      K 2 (l ∘ π) (x ∘ π) = (π.sign : ℂ) * K 2 l x := by
    simp only [K, orderedField, allocate, hAlt l x π, sourceRGRawColorContraction_comp,
      mul_left_comm (_ : ℂ) (π.sign : ℂ), ← Finset.mul_sum, tsum_mul_left, mul_add]
  have hStep := hSymbol κ hκ hκCap X j e i t q
    (fun α m x π => hK (fun k => (α k,m k)) (fun k => x k + anchor e) π) hMass hq
  have hLocal := routeBRestoredInitialOrdinaryQuartic_singleton_local_of_diagonalRead
    A b g c V hfin hV hGuard j e i t hDiag
  rw [hStep]
  change _ + (X.source (j+1) e i t - _) = _
  exact add_eq_left.mpr (sub_eq_zero.mpr hLocal)

end TiltedIsing.Impl.RG.Packet3
