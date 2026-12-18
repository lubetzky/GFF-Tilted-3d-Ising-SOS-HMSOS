-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLogOrder

/-! # Marked logarithmic orders from grouped incoming word sums -/

public section

open MeasureTheory
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The ordinary, single-mark and mixed vertex entries extracted from a
prepared amplitude input for an ordered pair of marked vertices. -/
@[expose] noncomputable def finiteWindowGroupedMixedVertex {d : ℕ}
    (k : ℕ) (X : (Fin 2 → ℂ) → Alg d) (i l : Fin k) : Fin k → Alg d :=
  let b := basis d
  let one (s : Fin 2) := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
  let two := ∑ v, gmt20MixedDerivative (fun t => b.coord v (X t)) • b v
  let base (_ : Fin k) := X 0
  if l = i then Function.update base i two
  else Function.update (Function.update base i (one 1)) l (one 0)

/-- The fixed mixed order sums over the two marked vertices and their
retained cuts, with the signed grouped expansion in each allocated vertex. -/
theorem finiteWindowGroupedMixedAllocation_hasSum_of_incoming
    {r : ℕ} (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (Y : Fin (r+1) → Fin (r+1) → Fin (r+1) →
      Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let alloc (i l : Fin (r+1)) : Fin 2 → Fin (r+1) := ![l,i]
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ V, b.coord u (Q V) = b.coord u V) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 2 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ i l h v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (alloc i l) h p)))
        (b.coord v (Q (Y i l h)))) →
    (∀ i l, finiteWindowGroupedCutMass w g j κ ρ R R U col (alloc i l) < ⊤) →
    HasSum (fun p : Σ _ : Fin (r+1) × Fin (r+1), FiniteWindowGroupedCutIndex r =>
      finiteWindowGroupedCutRead w g j U col q (alloc p.1.1 p.1.2) u p.2)
      (∑ i, ∑ l, ((r+1).factorial : ℂ)⁻¹ * b.coord u (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun h => splitAlg (substitute (Y i l h)))))) := by
  intro c T C Q b alloc hNeutral hMask hV hRows hMass
  let eval (p : Fin (r+1) × Fin (r+1)) :=
    ((r+1).factorial : ℂ)⁻¹ * b.coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun h => splitAlg (substitute (Y p.1 p.2 h)))))
  let rows (p : Fin (r+1) × Fin (r+1)) (v : FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedCutRead w g j U col q (alloc p.1 p.2) u v
  have hRead (p : Fin (r+1) × Fin (r+1)) : HasSum (rows p) (eval p) :=
    finiteWindowGroupedLogOrder_hasSum_of_incoming w g j κ ρ R R hκ hρ hR
      U col q (alloc p.1 p.2) u hu hNeutral hV (Y p.1 p.2) (hRows p.1 p.2) hMask (hMass p.1 p.2)
  have hAbs : Summable (fun p : Σ _ : Fin (r+1) × Fin (r+1), FiniteWindowGroupedCutIndex r =>
      ‖rows p.1 p.2‖) :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨fun p => (hRead p).summable.norm, Summable.of_finite⟩
  change HasSum _ (∑ i, ∑ l, eval (i,l))
  rw [← Fintype.sum_prod_type eval]
  exact (hasSum_fintype eval).sigma_of_hasSum hRead hAbs.of_norm

/-- The allocation sum with these vertices is the mixed derivative of
the actual logarithmic order, with the same amplitude history. -/
theorem finiteWindowGroupedMixedVertex_logOrder_eq
    (w : Window) (g : ℝ) (j k : ℕ) (hj : j < jointStop w)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j))
    gmt20MixedDerivative (fun t => read (stepLogCoefficient C (substitute (X t)) k)) =
      ∑ i : Fin k, ∑ l : Fin k, (k.factorial : ℂ)⁻¹ * read (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun h => splitAlg (substitute (finiteWindowGroupedMixedVertex k X i l h))))) := by
  exact packet8_finiteWindowPreparedLogOrder_mixedDerivative_allocations w g J a j k hj hreg read

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
