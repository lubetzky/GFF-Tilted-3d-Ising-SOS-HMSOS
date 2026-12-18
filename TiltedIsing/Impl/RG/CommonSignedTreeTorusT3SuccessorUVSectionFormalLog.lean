-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityNilpotent
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityCentering
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorScalarNormalOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered

/-! # The finite normalized logarithm on the formal activity section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann PowerSeries

/-- In a normalized Gaussian activity series, removing the scalar from the
connected orders gives the same finite logarithm polynomial used on the
exterior carrier. This identity keeps every activity coefficient, including
products of differently tagged primitives. -/
theorem uvSection_formalConnected_eq_centeredOrders
    {d : ℕ} (f : PowerSeries (Algebra d)) (hf : PowerSeries.coeff 0 f = 1) :
    let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let π : Algebra d →ₐ[ℂ] Algebra d := (Algebra.ofId ℂ (Algebra d)).comp ε
    let L := firstSourceOrdinaryLogSeries f
    let M := PowerSeries.map π.toRingHom L
    let N := vacuumPlanarSpatial_activityExp (-M) * f
    let bound := (Finset.univ : Finset (Finset (Fin (2*d)))).card
    L - M = ∑ r ∈ (Finset.range (bound+1)).erase 0,
      (((-1 : ℂ) ^ (r-1)) / (r : ℂ)) • (N-1)^r := by
  intro ε π L M N bound
  have hπ (a b : Algebra d) : Commute (π a) b := by
    change Commute (algebraMap ℂ (Algebra d) (ε a)) b
    exact Algebra.commutes _ _
  have h := physicalActivity_centeredLog_eq_normalized π hπ f hf
  change PowerSeries.coeff 0 N = 1 ∧ firstSourceOrdinaryLogSeries N = L - M at h
  have hπL : PowerSeries.map π.toRingHom (L - M) = 0 := by
    ext n
    simp only [map_sub, PowerSeries.coeff_map, M]
    change π (PowerSeries.coeff n L) - π (π (PowerSeries.coeff n L)) = 0
    have hIdem (a : Algebra d) : π (π a) = π a := by
      change algebraMap ℂ (Algebra d) (ε (algebraMap ℂ (Algebra d) (ε a))) = _
      simp [π]
    rw [hIdem, sub_self]
  have hExp : vacuumPlanarSpatial_activityExp (L - M) = N := by
    rw [← h.2, vacuumPlanarSpatial_activityExp_logSeries N h.1]
  have hπN : PowerSeries.map π.toRingHom N = 1 := by
    rw [← hExp, ← vacuumPlanarSpatial_activityExp_map, hπL, physicalActivityExp_zero]
  have hZero (n : ℕ) : ε (PowerSeries.coeff n (N - 1)) = 0 := by
    have hc := congrArg (fun P => ε (PowerSeries.coeff n P)) (sub_eq_zero.mpr hπN)
    rw [← map_one (PowerSeries.map π.toRingHom), ← map_sub, PowerSeries.coeff_map, map_zero] at hc
    change ε (algebraMap ℂ (Algebra d) (ε (PowerSeries.coeff n (N - 1)))) = ε 0 at hc
    simpa using hc
  have hNil : (N - 1) ^ (bound + 1) = 0 := by
    refine pow_eq_zero_of_le ?_ (physicalActivity_pow_eq_zero_of_zeroAugmentation (N - 1) hZero)
    apply Nat.succ_le_succ
    simpa only [GeneratorSpace, Module.finrank_fintype_fun_eq_card, Finset.card_univ, bound] using
      Fintype.card_le_of_injective (fun i : Fin (2*d) => ({i} : Finset (Fin (2*d))))
        (fun i j hij => by simpa using hij)
  exact h.2.symm.trans (PhysicalT3Successor.logSeries_eq_finite_of_nilpotent N h.1 hNil)

end TiltedIsing.Impl.RG.Packet3
