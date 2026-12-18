-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMarkedMeasure
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import TiltedIsing.Impl.RG.RouteBReferenceBareOneSourceMass
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceEndpoint

/-! # The bare order of the same compact UV selection -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference
open Weak51.FiniteWindow

private theorem viaUV_eq_of_const (D : AdaptedInfraredCutoffData)
    (v : (L : ℝ) → 0 < L → ℕ → ℂ) (a p : ℂ)
    (hv : ∀ L hL M, v L hL M = a) (hp : ViaUV D 0 v p) : p = a := by
  refine tendsto_nhds_unique hp.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have h : Tendsto (if h : 0 < L then v L h else fun _ => 0) atTop (𝓝 a) := by
    rw [dif_pos hL, show v L hL = fun _ => a from funext (hv L hL)]
    exact tendsto_const_nhds
  exact h.limUnder_eq.symm

/-- The bare marked order on the UV-first selection is the signed local atom
at degree two. The native finite-cutoff coefficient gives both its support
and its two orderings. -/
theorem routeB_fieldPinnedBareOrder_eq_dirac_of_viaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders)
    (χ : Fin 1 → Bool) (β : Fin 2 → Bool × Bool) :
    let width := packet7InitialRadius D / 2
    (∀ E, MeasurableSet E → ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M 0 χ β (.inl 0) E) (V 2 1 (by decide) χ β 0 E)) →
    V 2 1 (by decide) χ β 0 = VectorMeasure.dirac 0
      (if β = ![(χ 0, true), (χ 0, false)] then (1/2 : ℂ)
        else if β = ![(χ 0, false), (χ 0, true)] then -(1/2 : ℂ) else 0) := by
  classical
  intro width hVia
  let b : ℂ := if β = ![(χ 0, true), (χ 0, false)] then 1/2
    else if β = ![(χ 0, false), (χ 0, true)] then -(1/2) else 0
  have hFinite (L : ℝ) (hL : 0 < L) (M : ℕ) :
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M 0 χ β (.inl 0) = VectorMeasure.dirac 0 b := by
    intro hT
    let : Fact (0 < width * L) := ⟨hT⟩
    let U := nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
      ⟨1, by norm_num⟩ 0 M 0 χ β (.inl 0)
    have hmass : U univ = b := nativeUVC3TopCoefficient_freeOneSource_mass
      (width * L) width hT (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 M χ β (.inl 0)
    have hzero (E : Set ((Fin 2 ⊕ Fin 1) → ℝ × ℝ)) (hE : MeasurableSet E) (hz : 0 ∉ E) :
        U E = 0 := by
      unfold U
      rw [nativeUVC3TopCoefficient_freeOneSource_eq (width * L) width hT
        (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ 0 M 0,
        nativeUVC3TopCoefficient_unit_emptyBand]
      exact referenceUV_torusCoefficient_bareSource_apply_eq_zero (width * L) hT
        _ χ β 0 0 0 (.inl 0) E hE hz
    ext E hE : 1
    change U E = _
    by_cases h0 : 0 ∈ E
    · rw [VectorMeasure.dirac_apply_of_mem hE h0]
      have hc := hzero Eᶜ hE.compl (fun h => h h0)
      rw [VectorMeasure.of_compl hE, sub_eq_zero] at hc
      exact hc.symm.trans hmass
    · rw [VectorMeasure.dirac_apply_of_notMem h0]
      exact hzero E hE h0
  ext E hE : 1
  let a := (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) b) E
  exact viaUV_eq_of_const D _ a _ (fun L hL M =>
    congrArg (fun U : VectorMeasure _ ℂ => U E) (hFinite L hL M)) (hVia E hE)

/-- Above the two retained fields of the bare insertion, the selected marked
order zero vanishes by its finite-cutoff degree bound. -/
theorem routeB_fieldPinnedBareOrder_eq_zero_of_viaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) {f : ℕ} (hf : 2 < f)
    (χ : Fin 1 → Bool) (β : Fin f → Bool × Bool) :
    let width := packet7InitialRadius D / 2
    (∀ E, MeasurableSet E → ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M 0 χ β (.inl ⟨0, by omega⟩) E) (V f 1 hf.le χ β 0 E)) →
    V f 1 hf.le χ β 0 = 0 := by
  intro width hVia
  ext E hE : 1
  refine viaUV_eq_of_const D _ 0 _ (fun L hL M => ?_) (hVia E hE)
  let hT := mul_pos (packet7C3PositionScale_pos D) hL
  let : Fact (0 < width * L) := ⟨hT⟩
  exact congrArg (fun U : VectorMeasure _ ℂ => U E)
    (nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (by simpa using hf)
      (width * L) width hT (packet7C3PositionScale_pos D)
      ⟨1, by norm_num⟩ 0 M χ β (.inl ⟨0, by omega⟩))

end TiltedIsing.Impl.RG.Packet3
