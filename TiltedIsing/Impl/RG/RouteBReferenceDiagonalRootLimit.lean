-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedRun
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalProbe
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

import Mathlib.Analysis.Normed.Group.Tannery

/-! # Zero-transfer root sums for the oriented reference run -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters
open Weak51.FiniteWindow.TwoRun
open scoped Topology

/-- A common mass over the retained coordinates and ordered roots permits
the zero-transfer test of the interacting read. The carry, self roots and
branching roots enter with their signed coefficients. -/
theorem Item5PrimitivePrefix.bilinearRead_hasSum_roots_of_summable
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (i t : Fin 2) :
    let a : Fin 2 → JetLeg := fun l =>
      ((![jetBlackLabel i, jetWhiteLabel t] : Fin 2 → Fin 4) l, JetMultiIndex.zero)
    let row (u : (Fin 2 → Pt) × OrderedFieldRoot) :=
      orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2 a
        (fun l => u.1 l + anchor e)
    Summable (fun u => ‖row u‖) → HasSum row (X.bilinearRead j e i t) := by
  intro a row hm
  suffices h : X.bilinearRead j e i t = ∑' u, row u by
    rw [h]
    exact hm.of_norm.hasSum
  rw [Item5PrimitivePrefix.bilinearRead, item5_bilinearSymbol_zero, hm.of_norm.tsum_prod]
  apply tsum_congr
  intro x
  exact (orderedField_eq_tsum_roots_of_summable (X.paired j) (X.sourcePrepared j)
    [e] 2 a (fun l => x l + anchor e) (hm.prod_factor x))

/-- Taking the period limit on a common ordered root carrier compares the
oriented run with the native density. The finite probe here is calibrated
in the units of the original insertion, before the outgoing field division. -/
theorem routeBOrientedTaylorRun_diagonal_of_dominated_native_roots
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2)
    (F : ℝ → (Fin 2 → Pt) × OrderedFieldRoot → ℂ)
    (M : (Fin 2 → Pt) × OrderedFieldRoot → ℝ) (hM : Summable M) :
    let D := physicalNativeShellChart A
    let X := (routeBOrientedTaylorRun A b g c V hfin).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let a : Fin 2 → JetLeg := fun l =>
      ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero)
    let row (u : (Fin 2 → Pt) × OrderedFieldRoot) :=
      orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2 a
        (fun l => u.1 l + anchor e)
    nativeDivisor D g (j+1) ≠ 0 → q₀ ≠ 0 →
    Tendsto (fun L : ℝ => nativeFiniteDensity D g w L (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w)) →
    (∀ᶠ L in atTop, ∀ u, ‖F L u‖ ≤ M u) →
    (∀ u, Tendsto (fun L => F L u) atTop (𝓝 (row u))) →
    (∀ᶠ L in atTop, HasSum (F L)
      (c e.2 i / q₀ * nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
        (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian g w w (j+1) L))) →
    X.bilinearRead j e i i =
      c e.2 i * (nativeDivisor D g (j+1) * packet7C3Density D g (j+1) w) := by
  intro D X w q₀ a row hdiv hq₀ hdensity hbound hrow hsum
  have hmass : Summable (fun u => ‖row u‖) := hM.of_nonneg_of_le
    (fun u => norm_nonneg _) (fun u => le_of_tendsto (tendsto_norm.comp (hrow u))
      (hbound.mono (fun _ h => h u)))
  have hlattice := tendsto_tsum_of_dominated_convergence hM hrow hbound
  rw [(X.bilinearRead_hasSum_roots_of_summable j e i i hmass).tsum_eq] at hlattice
  have hnative := (nativeSourceProbe_tendsto_of_finiteDensity D g w (j+1)
    hdiv hq₀ hdensity).const_mul (c e.2 i / q₀)
  have heq := tendsto_nhds_unique hlattice
    (hnative.congr' (hsum.mono fun _ h => h.tsum_eq.symm))
  rw [heq]
  change c e.2 i / q₀ *
      (nativeDivisor D g (j+1) * q₀ * packet7C3Density D g (j+1) w) = _
  field_simp [hq₀]

end TiltedIsing.Impl.RG.Packet3
