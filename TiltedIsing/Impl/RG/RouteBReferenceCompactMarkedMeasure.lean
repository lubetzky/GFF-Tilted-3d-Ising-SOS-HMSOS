-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVMeasureRepin
public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
public import TiltedIsing.Impl.RG.FiniteWindowHistory
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingTuple
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceEndpoint
import all TiltedIsing.Impl.RG.RouteBReferenceOrders

/-! # Identification of the positive UV measures on the compact selection -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The field-pinned positive UV orders of the compact selection are the
source-pinned marked orders translated to the first field. The geometric
cutoff bound fixes the same diagonal before taking the volume limit. -/
theorem routeB_fieldPinnedOrders_eq_map_of_compactLimits
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let pin : Fin f ⊕ Fin 1 := .inl ⟨0, by omega⟩
    let s := packet7InitialRadius D / 2
    let L (k : ℕ) := referencePlanar_side k
    let C (k r : ℕ) :=
      letI : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
      nativeUVC3TopCoefficient (L k) s (referencePlanar_side_pos k)
        (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 k r χ β pin
    ∀ (U : ℕ → ℕ → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) (A δ : ℝ≥0∞),
      A ≠ ⊤ → 0 < δ →
      (∀ k, (∑' r, δ^r * VectorMeasure.etvDist (U k r) (C k r)) ≤ A * (3/4 : ℝ≥0∞)^k) →
      (∀ r, Tendsto (fun k => VectorMeasure.etvDist (U k r) (V f 1 hf.1 χ β r))
        atTop (𝓝 0)) →
      ∀ r, V f 1 hf.1 χ β (r+1) =
        (markedUVOrders D w f hf.1 β (r+1)).map (referenceUV_reanchor pin) := by
  intro χ pin s L C U A δ hA hδ hCut hVol r
  ext E hE : 1
  have hMass : Tendsto (fun k => C k (r+1) E) atTop (𝓝 (V f 1 hf.1 χ β (r+1) E)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (coefficient_diagonal_of_geometric U C _ (r+1) hδ hA hCut (hVol (r+1))) (fun _ => zero_le) ?_
    intro k
    change ‖C k (r+1) E - V f 1 hf.1 χ β (r+1) E‖ₑ ≤ _
    rw [← _root_.sub_apply]
    exact ((C k (r+1) - V f 1 hf.1 χ β (r+1)).enorm_measure_le_variation E).trans
      (measure_mono (Set.subset_univ E))
  exact tendsto_nhds_unique hMass
    (routeB_fieldPinnedUV_apply_tendsto_markedUVOrders_map D w f hf β r pin E hE)

/-- The compact selection has the signed bare atom at the first
field in the two surviving fermion slots, as a full measure. -/
theorem routeB_fieldPinnedBareOrder_eq_dirac_of_compactLimits
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) :
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let s := packet7InitialRadius D / 2
    let L (k : ℕ) := referencePlanar_side k
    let C (k r : ℕ) :=
      letI : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
      nativeUVC3TopCoefficient (L k) s (referencePlanar_side_pos k)
        (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 k r χ β (.inl 0)
    ∀ (U : ℕ → ℕ → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) (A δ : ℝ≥0∞),
      A ≠ ⊤ → 0 < δ →
      (∀ k, (∑' r, δ^r * VectorMeasure.etvDist (U k r) (C k r)) ≤ A * (3/4 : ℝ≥0∞)^k) →
      (∀ r, Tendsto (fun k => VectorMeasure.etvDist (U k r) (V 2 1 (by decide) χ β r))
        atTop (𝓝 0)) →
      V 2 1 (by decide) χ β 0 = VectorMeasure.dirac 0
        (if β = ![(χ 0, true), (χ 0, false)] then (1/2 : ℂ)
          else if β = ![(χ 0, false), (χ 0, true)] then -(1/2 : ℂ) else 0) := by
  classical
  intro χ s L C U A δ hA hδ hCut hVol
  let B := V 2 1 (by decide) χ β 0
  have hMass := (routeB_fieldPinnedOrders_mass_of_compactLimits D V w β U A δ hA hδ hCut hVol).1
  have hZero (E : Set ((Fin 2 ⊕ Fin 1) → ℝ × ℝ)) (hE : MeasurableSet E) (h0 : 0 ∉ E) :
      B E = 0 := by
    have hTest : Tendsto (fun k => C k 0 E) atTop (𝓝 (B E)) := by
      rw [tendsto_iff_enorm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (coefficient_diagonal_of_geometric U C B 0 hδ hA hCut (hVol 0)) (fun _ => zero_le) ?_
      intro k
      change ‖C k 0 E - B E‖ₑ ≤ _
      rw [← _root_.sub_apply]
      exact ((C k 0 - B).enorm_measure_le_variation E).trans (measure_mono (Set.subset_univ E))
    refine tendsto_nhds_unique hTest (tendsto_const_nhds.congr fun k => ?_)
    have : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
    have h := nativeUVC3TopCoefficient_freeOneSource_eq (L k) s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ 0 k 0 χ β (.inl 0)
    change 0 = C k 0 E
    rw [show C k 0 E = _ from congrArg (fun μ : VectorMeasure _ ℂ => μ E) h,
      nativeUVC3TopCoefficient_unit_emptyBand]
    exact (referenceUV_torusCoefficient_bareSource_apply_eq_zero (L k) (referencePlanar_side_pos k)
      _ χ β 0 0 0 (.inl 0) E hE h0).symm
  ext E hE : 1
  change B E = _
  by_cases h0 : 0 ∈ E
  · rw [VectorMeasure.dirac_apply_of_mem hE h0]
    have hComp := hZero Eᶜ hE.compl (fun h => h h0)
    rw [VectorMeasure.of_compl hE, sub_eq_zero] at hComp
    exact hComp.symm.trans hMass
  · rw [VectorMeasure.dirac_apply_of_notMem h0]
    exact hZero E hE h0

/-- Changing the planar pin preserves the joint Fourier test at
conserved momenta, including a singleton source at zero transfer. -/
theorem routeB_uvConservingFourier_eq_of_reanchor
    {I : Type*} [Fintype I] (j : I) (q : I → ℝ × ℝ) (hq : ∑ i, q i = 0)
    (V : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation] :
    let phase (x : I → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (x i)
    (∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ; V.map (referenceUV_reanchor j)]) =
      ∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ; V] := by
  classical
  intro phase
  let R := referenceUV_reanchor j (G := ℝ × ℝ)
  have hR : Measurable R := referenceUV_reanchor_measurable j
  have hp : Measurable phase := Finset.measurable_prod _ fun i _ =>
    (o4WardSamplingPhase_continuous (q i)).measurable.comp (measurable_pi_apply i)
  have hI : V.Integrable (phase ∘ R) := by
    apply Integrable.of_bound (hp.comp hR).aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by
      simp only [Function.comp_apply, phase, norm_prod, o4WardSamplingPhase_norm,
        Finset.prod_const_one, le_rfl]
  rw [VectorMeasure.integral_map hR hp.aestronglyMeasurable hI]
  congr 1
  funext x
  let E := Fintype.equivFin I
  let u := x ∘ E.symm
  let k := q ∘ E.symm
  have hk : (∑ l, k l) = 0 := by
    rw [← hq]
    exact Fintype.sum_equiv E.symm _ _ (fun _ => rfl)
  have h := o4WardSamplingPhase_prod_translate k u (-x j)
  rw [hk, show o4WardSamplingPhase 0 (-x j) = 1 by simp [o4WardSamplingPhase, momentumPairing],
    one_mul] at h
  calc
    phase (R x) = ∏ l, o4WardSamplingPhase (k l) (-x j + u l) :=
      Fintype.prod_equiv E _ _ fun i => by
        simp [k, u, R, referenceUV_reanchor, sub_eq_neg_add]
    _ = ∏ l, o4WardSamplingPhase (k l) (u l) := h
    _ = phase x := Fintype.prod_equiv E.symm _ _ (fun _ => rfl)

/-- The field-pinned orders specified by the UV-first limit on the
selected chart are the reanchored marked orders. The UV-first readout
determines the measures independently of the compact construction. -/
theorem routeB_fieldPinnedOrders_eq_map_of_viaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
    let s := packet7InitialRadius D / 2
    let pin : Fin f ⊕ Fin 1 := .inl ⟨0, by omega⟩
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    (∀ r E, MeasurableSet E → ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s * L) s hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M (r+1) χ β pin E) (V f 1 hf.1 χ β (r+1) E)) →
    ∀ r, V f 1 hf.1 χ β (r+1) =
      (markedUVOrders D w f hf.1 β (r+1)).map (referenceUV_reanchor pin) := by
  intro s pin χ hVia r
  let K := Icc s s
  let sw : K := ⟨s, le_rfl, le_rfl⟩
  have hPos : K ⊆ Ioi 0 := fun _ hx => (packet7C3PositionScale_pos D).trans_le hx.1
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ, hκ, price, hPrice, γ, hγ, C, hC, F, hF, hTotal⟩ :=
    nativeUVC3_planeEndpoint_on_compact K isCompact_Icc hPos 1 zero_lt_one top
  let W : RouteBReferenceOrders := fun n m hn τ α k => F n m hn τ α sw k
  obtain ⟨U, A, δ, hA, hδ, hCut, hVol, hPin⟩ := hF f 1 hf.1 χ β
  have hOuter (n : ℕ) (η : ℝ≥0∞) (hη : 0 < η) : ∀ᶠ L : Ici (1 : ℝ) in atTop,
      VectorMeasure.etvDist (U sw L n) (W f 1 hf.1 χ β n) ≤ η :=
    (hVol n η hη).mono fun L hL => hL sw
  have hAlt := routeB_nativeUVOrder_viaUV_of_compactLimits D χ β pin
    (U sw) (W f 1 hf.1 χ β) A δ hA hδ (hCut sw) hOuter top
  have hSide (k : ℕ) : 1 ≤ referencePlanar_side k := by
    unfold referencePlanar_side
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let L (k : ℕ) : Ici (1 : ℝ) := ⟨referencePlanar_side k, hSide k⟩
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop.mpr fun t => referencePlanar_side_tendsto.eventually_ge_atTop t.val
  have hW := routeB_fieldPinnedOrders_eq_map_of_compactLimits D W w f hf β
    (fun k => U sw (L k)) A δ hA hδ (fun k => hCut sw (L k) top k)
    (fun n => ENNReal.tendsto_nhds_zero.mpr fun η hη => hL.eventually (hOuter n η hη)) r
  rw [← hW]
  ext E hE : 1
  exact tendsto_nhds_unique (hVia r E hE).2 (hAlt (r+1) E).2

end TiltedIsing.Impl.RG.Packet3
