-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral
public import TiltedIsing.Impl.Reference.NativeLagRows

/-! # Finite density calibration and Route B's diagonal source probe -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- Undo the finite insertion calibration and the outgoing field division
before taking the large-period limit of the raw diagonal coefficient. -/
theorem nativeSourceProbe_tendsto_of_finiteDensity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hdiv : nativeDivisor D g j ≠ 0)
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    {q : ℂ}
    (hq : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop (𝓝 q)) :
    Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g w w j L)) atTop
      (𝓝 (nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g 0 w * q)) := by
  apply (hq.const_mul (nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g 0 w)).congr
  intro L
  simp only [nativeFiniteDensity, nativeOutgoingProbe, nativeCalibratedInsertion,
    LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [← mul_assoc, mul_assoc (nativeDivisor D g j),
    mul_inv_cancel₀ hcal, mul_one, ← mul_assoc, mul_inv_cancel₀ hdiv, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Native density convergence supplies the diagonal probe of the sampled
run. The remaining matching input compares the lattice bilinear with the
calibrated native coefficient in its pre-absorption field units. -/
theorem packet8RouteBReferenceMixedRun_singleton_local_of_finiteDensity_and_diagonalRead
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ n, V f m hf χ α n = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
    let D := physicalNativeShellChart A
    let X := packet8RouteBReferenceMixedRun A b g c V hfin
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    packet7C3OutgoingDensity D g 0 w ≠ 0 →
    Tendsto (fun L : ℝ => nativeFiniteDensity D g w L (k+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (k+1) w)) →
    (i = j → X.toPrimitive.bilinearRead k e i j =
      c e.2 i * (nativeDivisor D g (k+1) * packet7C3Density D g (k+1) w)) →
    X.source (k+1) e i j = (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e i j := by
  intro D X w hcal hDensity hRead
  have hdiv (n : ℕ) : nativeDivisor D g (n+1) ≠ 0 := hratio (n+1)
  have hfield₁ : packet7C3Field D g 1 ≠ 0 := by
    intro hzero
    apply hcal
    simp [packet7C3OutgoingDensity, hzero]
  have hfield (n : ℕ) : packet7C3Field D g (n+1) ≠ 0 := by
    induction n with
    | zero => exact hfield₁
    | succ n ih =>
      rw [nativeField_succ D g (n+1)]
      exact mul_ne_zero ih (hdiv n)
  refine packet8RouteBReferenceMixedRun_singleton_local_of_orderSupport_and_diagonal_probe
    A b g c V hfin hV hratio k e i j (hfield k) (fun hij => ?_)
  refine ⟨nativeDivisor D g (k+1) * packet7C3OutgoingDensity D g 0 w *
    packet7C3Density D g (k+1) w, nativeSourceProbe_tendsto_of_finiteDensity D g w
      (k+1) (hdiv k) hcal hDensity, ?_⟩
  rw [hRead hij]
  change _ = c e.2 i * (nativeDivisor D g (k+1) * packet7C3OutgoingDensity D g 0 w *
    packet7C3Density D g (k+1) w) / packet7C3OutgoingDensity D g 0 w
  field_simp [hcal] <;> ring

end TiltedIsing.Impl.RG.Packet3
