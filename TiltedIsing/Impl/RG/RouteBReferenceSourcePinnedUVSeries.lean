-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMarkedMeasure
import TiltedIsing.Impl.Reference.MarkedUVReadoutAbsolute

/-! # The matched compact UV series with its source pin -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow

/-- The UV-first singleton orders can be summed in source-pinned coordinates
with the compact series' own variation bound. The bare term is carried
verbatim and every positive order is the native marked measure. -/
theorem routeB_sourcePinnedUVSeries_of_viaUV
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (w : ℤˣ)
    (g : ℝ) (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
    let s := packet7InitialRadius D / 2
    let pin : Fin f ⊕ Fin 1 := .inl ⟨0, by omega⟩
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let u : ℂ := (g : ℂ) / (packet7C3Parameters D).discriminant
    (∀ r E, MeasurableSet E → ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < s * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (s * L) s hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M (r+1) χ β pin E) (V f 1 hf.1 χ β (r+1) E)) →
    (∀ᵐ x ∂(V f 1 hf.1 χ β 0).variation, x pin = 0) →
    (∑' r : ℕ, (u^r • V f 1 hf.1 χ β r).variation univ) ≠ ⊤ →
    ∃ U : ℕ → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ,
      U 0 = V f 1 hf.1 χ β 0 ∧
      (∀ r, U (r+1) = markedUVOrders D w f hf.1 β (r+1)) ∧
      (∀ r, (U r).map (referenceUV_reanchor pin) = V f 1 hf.1 χ β r) ∧
      (∀ r, (U r).variation univ = (V f 1 hf.1 χ β r).variation univ) ∧
      (∑' r : ℕ, (u^r • U r).variation univ) ≠ ⊤ := by
  classical
  intro s pin χ u hVia hPin hMass
  let R (j : Fin f ⊕ Fin 1) := referenceUV_reanchor j (G := ℝ × ℝ)
  let pin' : Fin f ⊕ Fin 1 := .inr 0
  let Y := V f 1 hf.1 χ β
  let U : ℕ → VectorMeasure _ ℂ
    | 0 => Y 0
    | r+1 => markedUVOrders D w f hf.1 β (r+1)
  have hR (j : Fin f ⊕ Fin 1) : Measurable (R j) := referenceUV_reanchor_measurable j
  have hSelf (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (j : Fin f ⊕ Fin 1) (hj : ∀ᵐ x ∂μ.variation, x j = 0) : μ.map (R j) = μ := by
    let S := {x : (Fin f ⊕ Fin 1) → ℝ × ℝ | x j = 0}
    have hS : MeasurableSet S := (measurable_pi_apply j) (measurableSet_singleton 0)
    have hnull : μ.variation Sᶜ = 0 := ae_iff.mp hj
    have hzero (E : Set ((Fin f ⊕ Fin 1) → ℝ × ℝ)) (hE : MeasurableSet E) :
        μ (E ∩ Sᶜ) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hS.compl).mp hnull _ Set.inter_subset_right (hE.inter hS.compl)
    have hcut (E : Set ((Fin f ⊕ Fin 1) → ℝ × ℝ)) (hE : MeasurableSet E) :
        μ E = μ (E ∩ S) := by
      have hRestrict := congrArg (fun v : VectorMeasure _ ℂ => v E) (μ.restrict_add_restrict_compl hS)
      simpa only [_root_.add_apply, VectorMeasure.restrict_apply, hS, hS.compl, hE,
        hzero E hE, add_zero] using hRestrict.symm
    ext E hE : 1
    rw [VectorMeasure.map_apply _ (hR j) hE, hcut _ ((hR j) hE), hcut E hE]
    congr 1
    ext x
    have hsame (hx : x ∈ S) : R j x = x := by
      funext i
      exact sub_eq_self.mpr hx
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hx, hj⟩
      exact ⟨hsame hj ▸ hx, hj⟩
    · rintro ⟨hx, hj⟩
      exact ⟨by rwa [hsame hj], hj⟩
  have hMap (r : ℕ) : (U r).map (R pin) = Y r := by
    cases r with
    | zero => exact hSelf (Y 0) pin hPin
    | succ r => exact (routeB_fieldPinnedOrders_eq_map_of_viaUV D V w f hf β hVia r).symm
  have hMassEq (r : ℕ) : (U r).variation univ = (Y r).variation univ := by
    have hLe (v : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) (j : Fin f ⊕ Fin 1) :
        (v.map (R j)).variation univ ≤ v.variation univ :=
      (VectorMeasure.variation_map_le univ).trans_eq (by
        rw [Measure.map_apply (hR j) MeasurableSet.univ, preimage_univ])
    cases r with
    | zero => rfl
    | succ r =>
      have hJ := markedUVOrders_source_pin_ae D w f hf β r
      have hRestore : (Y (r+1)).map (R pin') = U (r+1) := by
        calc
          (Y (r+1)).map (R pin') = ((U (r+1)).map (R pin)).map (R pin') :=
            congrArg (fun v => v.map (R pin')) (hMap (r+1)).symm
          _ = (U (r+1)).map (R pin') := by
            ext E hE : 1
            rw [VectorMeasure.map_apply _ (hR pin') hE,
              VectorMeasure.map_apply _ (hR pin) ((hR pin') hE),
              VectorMeasure.map_apply _ (hR pin') hE]
            apply congrArg (fun S => U (r+1) S)
            ext x : 1
            have hcomp : R pin' (R pin x) = R pin' x := by
              funext i
              change (x i - x pin) - (x pin' - x pin) = x i - x pin'
              abel
            simp only [mem_preimage, hcomp]
          _ = U (r+1) := hSelf _ pin' hJ
      have hl := hLe (Y (r+1)) pin'
      have hr := hLe (U (r+1)) pin
      rw [hRestore] at hl
      rw [hMap (r+1)] at hr
      exact le_antisymm hl hr
  refine ⟨U, rfl, fun _ => rfl, hMap, hMassEq, ?_⟩
  simpa only [VectorMeasure.variation_smul, Measure.smul_apply, hMassEq] using hMass

end TiltedIsing.Impl.RG.Packet3
