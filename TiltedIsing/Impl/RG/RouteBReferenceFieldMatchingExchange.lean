-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldFourier
public import TiltedIsing.Impl.RG.RouteBReferenceFieldConnectedMatchings

/-! # Regrouping the tested branching root by connected matchings -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3

/-- At a branching root the finite signed matching sum replaces the compatible
histories at each ordered Fourier tuple, owner map, permutation and internal
word. The absolute budget for the grouped rows follows from the history budget. -/
theorem packet9RouteB_allocatedFieldFourier_groupedMatchings
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : SourceWord → Raw)
    {I : Type*} (e : I → SourceWord) (a : I → Fin d.external → JetLeg)
    (x : I → Fin d.external → Pt) (test : I → ℂ) :
    let J := Σ i : I, (Fin (e i).length → Fin (r+1)) ×
      (Equiv.Perm (Fin d.external) × (Fin (d.pairs+d.pairs) → JetLeg × Pt))
    let raw (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
      routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (x v.1) v.2 * test v.1
    let grouped (v : J) :=
      let A := d.family
      let (owner, π, z) := v.2
      let K := sourceRGRawMaskedInput A d.mask (fun j => U (subword (e v.1) owner j))
      let C := jetKernelOneStepCovariance G.value z
      ((((r+1).factorial : ℂ)⁻¹ * ((e v.1).length.factorial : ℂ)⁻¹) *
        (∏ j, ((subword (e v.1) owner j).length.factorial : ℂ)) *
        (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
          (jetKernelOneStepDatumNormalization A *
            jetKernelOneStepInputProduct A K
              (jetKernelOneStepOccurrences z (a v.1 ∘ π) (x v.1 ∘ π)))) *
        (A.wickSign * ∑ σ : Equiv.Perm (Fin d.pairs),
          if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
            gaussianMomentCoefficient C σ else 0)) * test v.1
    Summable (fun v => ‖raw v‖) →
      Summable (fun v => ‖grouped v‖) ∧ (∑' v, raw v) = ∑' v, grouped v := by
  classical
  intro J raw grouped hRaw
  let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let E : (J × H) ≃ Σ i : I, RouteBAllocatedFieldHistory d (e i) :=
    { toFun := fun (⟨i,owner,π,z⟩,h) => ⟨i,owner,π,z,h⟩
      invFun := fun ⟨i,owner,π,z,h⟩ => (⟨i,owner,π,z⟩,h)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let row (v : J × H) := raw (E v)
  have hRow : Summable (fun v => ‖row v‖) := E.summable_iff.mpr hRaw
  have hGroup (v : J) : (∑ h : H, row (v,h)) = grouped v := by
    obtain ⟨i,owner,π,z⟩ := v
    change (∑ h : H, routeBAllocatedFieldHistoryRow G d U (e i) (a i) (x i)
      (owner,π,z,h) * test i) = _
    rw [← Finset.sum_mul]
    exact congrArg (· * test i)
      (packet9RouteB_allocatedFieldHistory_sum_eq_connectedMatchings G d U
        (e i) (a i) (x i) owner π z)
  refine ⟨?_, ?_⟩
  · have hMass := (summable_prod_of_nonneg (fun v => norm_nonneg (row v))).mp hRow
    refine hMass.2.of_nonneg_of_le (fun v => norm_nonneg (grouped v)) fun v => ?_
    rw [← hGroup v, tsum_fintype]
    exact norm_sum_le _ _
  · rw [← E.tsum_eq raw, hRow.of_norm.tsum_prod]
    exact tsum_congr fun v => (tsum_fintype _).trans (hGroup v)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
