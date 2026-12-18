-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.FiniteWindowMarkedAllocationRead
import all TiltedIsing.Impl.Reference.PositionMaskedReads

public section

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The logarithmic order on a conserving receiving coordinate sums the actual
retained cuts over all ordered source allocations. The incoming jets use each
slot's original position in the list, including repeated sources. -/
theorem packet9MarkedRetainedOrder_hasSum_of_sectorJets
    (w : Window) (g : ℝ) (j r : ℕ) {m : ℕ}
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (κ ρ R : ℝ) [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (X : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L))
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    (∀ a, AnalyticAt ℂ (fun t => b.coord a (X t)) 0) →
    (∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ → ∀ a,
      HasSum (fun p : SelectedScalarInputWord => b.coord a (Q
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
        (iteratedFDeriv ℂ n (fun t => b.coord a (Q (X t))) 0
          (fun t => Pi.single (σ t) 1))) →
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ V, b.coord u (Q V) = b.coord u V) →
    (∀ f n β χ, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n β χ).variation) →
    (∀ alloc : Fin m → Fin (r + 1), finiteWindowGroupedCutMass w g j κ ρ R R U col alloc < ⊤) →
    HasSum (fun p : (Fin m → Fin (r + 1)) × FiniteWindowGroupedCutIndex r =>
      finiteWindowGroupedCutRead w g j U col q p.1 u p.2)
      (gmt20MixedDerivative fun t => b.coord u (stepLogCoefficient C (substitute (X t)) (r + 1))) := by
  classical
  intro c T C Q b hX hReads hNeutral hMask hV hMass
  let v (i : Fin m) : Fin m → ℂ := Pi.single i 1
  let L (a : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := hmsosSampledShell_allocatedDirections a v i
  let A (a : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    ∑ u, (iteratedFDeriv ℂ (L a i).length (fun t => b.coord u (X t)) 0 (L a i).get) • b u
  have hCoord (a : Fin m → Fin (r + 1)) (i : Fin (r + 1))
      (u : Finset (Fin (4 * irDim c w.L))) :
      b.coord u (Q (A a i)) =
        iteratedFDeriv ℂ (L a i).length (fun t => b.coord u (Q (X t))) 0 (L a i).get := by
    obtain ⟨e, he, hQ⟩ := coord_receivingProjection c w.L j u
    rcases he with he | he
    · have hZero (Z) : b.coord u (Q Z) = 0 := by rw [hQ, he, zero_mul]
      simp only [hZero, iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply]
    · have hOne (Z) : b.coord u (Q Z) = b.coord u Z := by rw [hQ, he, one_mul]
      simp only [hOne, A, Module.Basis.coord_apply, Module.Basis.repr_sum_self]
  have hReadback (a : Fin m → Fin (r + 1)) (i : Fin (r + 1)) u :
      HasSum (fun p : SelectedScalarInputWord =>
        b.coord u (Q (finiteWindowAllocatedTransferWord w U col q a i p)))
        (b.coord u (Q (A a i))) := by
    rw [hCoord]
    exact packet9AllocatedTransfer_hasSum_of_sectorJets w j U col q X hReads a i u
  let value (a : Fin m → Fin (r + 1)) :=
    ((r + 1).factorial : ℂ)⁻¹ * b.coord u (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (A a i)))))
  have hCuts (a : Fin m → Fin (r + 1)) :
      HasSum (finiteWindowGroupedCutRead w g j U col q a u) (value a) :=
    finiteWindowGroupedLogOrder_hasSum_of_incoming w g j κ ρ R R hκ hρ hR
      U col q a u hu hNeutral hV (A a) (hReadback a) hMask (hMass a)
  have hAbs : Summable (fun p : (Σ _ : Fin m → Fin (r + 1), FiniteWindowGroupedCutIndex r) =>
      ‖finiteWindowGroupedCutRead w g j U col q p.1 u p.2‖) :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨fun a => (hCuts a).summable.norm, Summable.of_finite⟩
  rw [packet9_stepLog_mixedDerivative_eq_allocations C X (b.coord u) hX]
  let sumIndex := Equiv.sigmaEquivProd (Fin m → Fin (r + 1)) (FiniteWindowGroupedCutIndex r)
  let term (p : (Fin m → Fin (r + 1)) × FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedCutRead w g j U col q p.1 u p.2
  apply (sumIndex.hasSum_iff (f := term)).mp
  exact (hasSum_fintype value).sigma_of_hasSum hCuts hAbs.of_norm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
