-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Labelled source directions in the common finite polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Topology

/-- Form the edge amplitudes by adding the amplitudes of every labelled
slot at the same edge. The two slots remain independent variables. -/
@[expose] noncomputable def vacuumPlanarSpatialSourceScatter
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E) :
    (Fin m → ℂ) →L[ℂ] CoefficientRgFiniteSource E := by
  classical
  let L : (Fin m → ℂ) →ₗ[ℂ] CoefficientRgFiniteSource E :=
    { toFun := fun a j => ∑ i, if e i = j then a i else 0
      map_add' := by
        intro a b
        funext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : e i = j <;> simp [h]
      map_smul' := by
        intro s a
        funext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : e i = j <;> simp [h] }
  exact L.toContinuousLinearMap

/-- Slot `i` contributes one unit at its edge irrespective of where the
other slots are placed. -/
theorem vacuumPlanarSpatialSourceScatter_single
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E) (i : Fin m) :
    vacuumPlanarSpatialSourceScatter e (Pi.single i 1) = Pi.single (e i) 1 := by
  classical
  funext j
  change (∑ k, if e k = j then (Pi.single i (1 : ℂ)) k else 0) = _
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply, eq_comm]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The mixed coefficient of the two labelled variables in the pulled-back
polynomial is the canonical two-edge coefficient, with the same factorial
when the chosen edges coincide. -/
theorem vacuumPlanarSpatial_twoReadout_scatter
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (f : CoefficientRgFiniteSource E → ℂ) (hf : AnalyticAt ℂ f 0) :
    (2 : ℂ)⁻¹ * sourceDirectionalDerivative [Pi.single 0 1, Pi.single 1 1]
      (fun a => f (vacuumPlanarSpatialSourceScatter e a)) 0 =
      coefficientRgSourceTaylorReadout f e := by
  let L := vacuumPlanarSpatialSourceScatter e
  let a (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
  have hfl : AnalyticAt ℂ (f ∘ L) 0 := hf.comp_of_eq (L.analyticAt 0) (map_zero L)
  have hlist : [a 0, a 1] = List.ofFn a := by simp [List.ofFn_succ]
  rw [show (fun t => f (vacuumPlanarSpatialSourceScatter e t)) = f ∘ L from rfl,
    show [Pi.single 0 1, Pi.single 1 1] = [a 0, a 1] from rfl, hlist,
    sourceDirectionalDerivative_ofFn hfl]
  obtain ⟨U, hsub, hU, hz⟩ := mem_nhds_iff.mp
    (show {x | AnalyticAt ℂ f x} ∈ 𝓝 0 from hf.eventually_analyticAt)
  have hpre := hU.preimage L.continuous
  have hLz : L 0 ∈ U := by simpa only [map_zero] using hz
  have hdiff : ContDiffOn ℂ 2 f U :=
    (show AnalyticOnNhd ℂ f U from fun _ hx => hsub hx).contDiffOn_of_completeSpace
  have hchain := L.iteratedFDerivWithin_comp_right hdiff hU.uniqueDiffOn hpre.uniqueDiffOn hLz
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre hLz, iteratedFDerivWithin_of_isOpen 2 hU hLz,
    map_zero] at hchain
  rw [hchain, ContinuousMultilinearMap.compContinuousLinearMap_apply, coefficientRgSourceTaylorReadout]
  have hfac : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
  simp only [L, a, vacuumPlanarSpatialSourceScatter_single, hfac]

end TiltedIsing.Impl.RG.Packet3

