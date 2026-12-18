-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalRootLimit
public import TiltedIsing.Impl.RG.RouteBReferenceNativeRootOrders
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Comparison at fixed ordinary order on the restored Route B run -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open GMT20Parameters TwoBlock Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Grassmann
open scoped Topology

/-- The number of ordinary children at a marked field root. The
carry and the unary self-contractions have no ordinary children. -/
@[expose] def orderedFieldRootOrdinaryOrder : OrderedFieldRoot → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨k, _⟩) => k+1

/-- At fixed ordinary order, sum the signed field roots and the two
source-relative retained positions of the diagonal probe. -/
@[expose] noncomputable def Item5PrimitivePrefix.diagonalOrdinaryOrder
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (i : Fin 2) (n : ℕ) : ℂ :=
  ∑' u : {u : (Fin 2 → Pt) × OrderedFieldRoot // orderedFieldRootOrdinaryOrder u.2 = n},
    orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.1.2 2
      (fun l => ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero))
      (fun l => u.1.1 l + anchor e)

/-- Grouping by ordinary order keeps the zero-order carry and self
contributions together, with each positive order preserving its
full signed colour sum. -/
theorem Item5PrimitivePrefix.bilinearRead_hasSum_diagonalOrdinaryOrder_of_summable
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (i : Fin 2) :
    let a : Fin 2 → JetLeg := fun l =>
      ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero)
    let row (u : (Fin 2 → Pt) × OrderedFieldRoot) :=
      orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2 a
        (fun l => u.1 l + anchor e)
    Summable (fun u => ‖row u‖) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) := by
  intro a row hmass
  exact (X.bilinearRead_hasSum_roots_of_summable j e i i hmass).tsum_fiberwise
    (fun u : (Fin 2 → Pt) × OrderedFieldRoot => orderedFieldRootOrdinaryOrder u.2)

/-- Compare the two signed diagonal probes by ordinary order. The
native fibre is the actual finite rooted cumulant, and the lattice
fibre is already summed over its retained positions and colour roots. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_of_dominated_orders
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2)
    (M : ℕ → ℝ) (hM : Summable M) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let S := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w
    let U := gmt20NativePotential P packet7C3UVProfile R packet7Gaussian g
    let F (L : ℝ) (n : ℕ) := c e.2 i / q₀ * nativeSourceProbe R L (0,0) w w
      (phiEmbed ((n.factorial : ℂ)⁻¹ •
        gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
          (Fin.cons (splitAlg (substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S j L))))
            (fun _ : Fin n => splitAlg (substitute
              (gmt20NativeShellInput P R L (nativeStepRatio D g j) (U j L)))))))
    nativeDivisor D g (j+1) ≠ 0 → q₀ ≠ 0 →
    Tendsto (fun L : ℝ => nativeFiniteDensity D g w L (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w)) →
    (∀ᶠ L in atTop, ∀ n, ‖F L n‖ ≤ M n) →
    (∀ n, Tendsto (fun L => F L n) atTop (𝓝 (X.diagonalOrdinaryOrder j e i n))) →
    (∀ᶠ L in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
        R packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute (gmt20NativeShellInput P R L (nativeStepRatio D g j) (U j L))) n)‖)) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    X.bilinearRead j e i i =
      c e.2 i * (nativeDivisor D g (j+1) * packet7C3Density D g (j+1) w) := by
  intro D X w q₀ R P S U F hdiv hq₀ hdensity hbound hrow hguards hX
  have hsum : ∀ᶠ L : ℝ in atTop,
      HasSum (F L) (c e.2 i / q₀ * nativeSourceProbe R L (0,0) w w (S (j+1) L)) :=
    hguards.mono fun L ⟨hUV, hIR, hVac⟩ =>
      routeB_nativeDiagonalProbe_hasSum_rootedOrders_of_vacuumLog D g w L j (c e.2 i / q₀)
        hUV hIR hVac
  have hlattice := tendsto_tsum_of_dominated_convergence hM hrow hbound
  rw [hX.tsum_eq] at hlattice
  have hnative := (nativeSourceProbe_tendsto_of_finiteDensity D g w (j+1)
    hdiv hq₀ hdensity).const_mul (c e.2 i / q₀)
  have heq := tendsto_nhds_unique hlattice
    (hnative.congr' (hsum.mono fun _ h => h.tsum_eq.symm))
  rw [heq]
  change c e.2 i / q₀ *
      (nativeDivisor D g (j+1) * q₀ * packet7C3Density D g (j+1) w) = _
  field_simp [hq₀]

end TiltedIsing.Impl.RG.Packet3
