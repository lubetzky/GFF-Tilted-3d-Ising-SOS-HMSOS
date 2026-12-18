-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedPrepared
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
import TiltedIsing.Impl.RG.FiniteWindowGeometricSummability

/-! # Coupling orders for the first auxiliary absorbed shell -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- One incoming coupling order of the actual auxiliary shell. The
reference kinetic term is a single order-zero entry of this family. -/
@[expose] noncomputable def finiteWindowAuxiliaryPreparedSeedOrder
    (w : Window) (g B : ℝ) (r : ℕ) : Alg (irDim (packet7InitialRadius w.D) B) :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g 0
  let K := localQuadratic c B (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  let V := ∑ u : Finset (Fin (4*irDim c B)), ((g : ℂ)^r * seedCoeff w B r u) • basis _ u
  rescaleEven (1+z)⁻¹ (V - if r = 0 then K else 0)

/-- The same signed coupling-order family represents all incoming masked
coordinates, on a fixed physical-window disc independent of the
auxiliary period and of the coordinate. -/
theorem finiteWindowAuxiliaryPreparedSeedOrder_hasSum (w : Window) :
    ∃ ρ > (0 : ℝ), ∀ (g B : ℝ), |g| < ρ →
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let Q := nativeReceivingLowModeProjection c B 0
    let A := gmt20NativeShellInput P c B (zAt w g 0) (ordinary w g 0 B)
    ∀ read : Alg (irDim c B) →ₗ[ℂ] ℂ,
      HasSum (fun r => read (Q (finiteWindowAuxiliaryPreparedSeedOrder w g B r))) (read (Q A)) := by
  classical
  obtain ⟨ρ,hρ,H⟩ := nativeWindowSeedCoeff_summable_small_of_ordered_majorant w
  refine ⟨ρ,hρ,?_⟩
  intro g B hg c P Q A read
  let z := zAt w g 0
  let K := localQuadratic c B (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  let test : Alg (irDim c B) →ₗ[ℂ] ℂ := read.comp (Q.toLinearMap.comp (rescaleEven (1+z)⁻¹))
  let V (r : ℕ) := ∑ u : Finset (Fin (4*irDim c B)), ((g : ℂ)^r * seedCoeff w B r u) • basis _ u
  change HasSum (fun r => test (V r - if r = 0 then K else 0))
    (test (ordinary w g 0 B - K))
  simp only [map_sub]
  have hK : HasSum (fun r : ℕ => test (if r = 0 then K else 0)) (test K) := by
    simpa only [apply_ite test, map_zero] using (hasSum_ite_eq 0 (test K))
  have hV : HasSum (fun r => test (V r)) (test (ordinary w g 0 B)) := by
    change HasSum (fun r => test (∑ u : Finset (Fin (4*irDim (packet7InitialRadius w.D) B)),
      ((g : ℂ)^r * seedCoeff w B r u) • basis _ u)) (test (seed w g B))
    simp only [seed, map_sum, map_smul, smul_eq_mul]
    exact hasSum_sum fun u _ => ((H B u g hg).hasSum).mul_right _
  exact hV.sub hK

/-- The first absorbed auxiliary kinetic series now uses the actual
coupling-order input. Only the scalar vacuum log needs a summability
estimate at this fixed window and auxiliary period. -/
theorem finiteWindowOrdinary_firstKinetic_hasSum_of_vacuumLog (w : Window) :
    ∃ ρ > (0 : ℝ), ∀ (g B : ℝ), |g| < ρ → 0 < B →
    (2 * Real.pi / packet7InitialRadius w.D) ≤ B →
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g 0
    let C := P.shellCovariance c B 0 z
    let A := gmt20NativeShellInput P c B z (ordinary w g 0 B)
    let Y := finiteWindowAuxiliaryPreparedSeedOrder w g B
    let K := nativeKineticTestTwo c B
    Summable (fun r => ‖scalarPart (stepLogCoefficient C (substitute A) r)‖) →
    HasSum (fun r : ℕ => ∑' p : Fin (r+1) → ℕ, ((r+1).factorial : ℂ)⁻¹ *
      K (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Y (p i)))))))
      (K (ordinary w g 1 B)) := by
  obtain ⟨ρ,hρ,H⟩ := finiteWindowAuxiliaryPreparedSeedOrder_hasSum w
  refine ⟨ρ,hρ,?_⟩
  intro g B hg hB hSize c P z C A Y K hv
  have h := finiteWindowOrdinary_kinetic_hasSum_of_auxiliaryMaskedRows w g B 0 hB
    (by simpa only [pow_zero, mul_one] using hSize)
    (finiteWindowOrdinary_zero_scalarPart w g B)
    Y
  exact h (fun u => (H g B hg ((basis _).coord u)).summable.norm)
    (fun u => H g B hg ((basis _).coord u)) hv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
