-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedPreparedSeedCharge
public import TiltedIsing.Impl.RG.RouteBSelectedMatchingRead
import TiltedIsing.Impl.RG.RouteBSelectedPinnedFieldPermutation
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.W4B1OrdinarySector

/-! # Conserved Fourier read of the marked L4 seed -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private theorem preparedMarkedSeed_fieldPermute
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) (π : Equiv.Perm (Fin f)) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
    let R (x : Pos f m) := referenceUV_reanchor o (x ∘ π.sumCongr (Equiv.refl (Fin m)))
    B f m (β ∘ π) col = (π.sign : ℂ) • (B f m β col).map R := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  dsimp only
  let o : Fin f ⊕ Fin (m+1) := .inl ⟨0, by omega⟩
  let R (x : Pos f (m+1)) :=
    referenceUV_reanchor o (x ∘ π.sumCongr (Equiv.refl (Fin (m+1))))
  have hR : Measurable R := (referenceUV_reanchor_measurable o).comp
    (Measurable.of_eval fun i => measurable_pi_apply _)
  let push : VM f (m+1) →ₗ[ℂ] VM f (m+1) := VectorMeasure.mapₗ R
  change prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin) f (m+1) (β ∘ π) col =
    (π.sign : ℂ) • push (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
      f (m+1) β col)
  simp only [prepared, sub_zero, packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he]
  have hJets : (∀ l, ((β ∘ π) l).2 = JetMultiIndex.zero) ↔
      ∀ l, (β l).2 = JetMultiIndex.zero :=
    ⟨fun h l => by simpa using h (π.symm l), fun h l => h (π l)⟩
  by_cases hβ : ∀ l, (β l).2 = JetMultiIndex.zero
  · simp only [ite_eq_left hβ, ite_eq_left (hJets.mpr hβ)]
    have hWord (χ : Fin (m+1) → Bool) :
        routeBReferenceUVMeasure D g V f (m+1) hf χ (fun l => ((β ∘ π) l).1) (hfin _ _ _ _ _) =
        (π.sign : ℂ) • push
          (routeBReferenceUVMeasure D g V f (m+1) hf χ (fun l => (β l).1) (hfin _ _ _ _ _)) := by
      unfold routeBReferenceUVMeasure
      apply referenceUV_sumCoefficients_smul_map _ _ _ _ _ _ hR
      intro r
      have hPerm : V f (m+1) hf χ (fun l => ((β ∘ π) l).1) r =
          (π.sign : ℂ) • (V f (m+1) hf χ (fun l => (β l).1) r).map R :=
        hV.fieldPermute hf he χ (fun l => (β l).1) r (by omega) π
      rw [hPerm, VectorMeasure.map_smul, smul_comm]
    simp only [_root_.map_smul, _root_.map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [hWord]
    simp only [smul_smul]
    congr 1
    ring
  · simp only [ite_eq_right hβ, ite_eq_right (fun h => hβ (hJets.mp h)), smul_zero, map_zero]

private theorem markedSeed_unflippedAverage_read (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (μ : Slots f m → ReferenceSamplingPlane) (hμ : ∑ l, μ l = 0) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (planeHalf_pos D)
      (∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f m (β ∘ π) col).map (fun x => x ∘ Sum.map π.symm id)) μ =
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (planeHalf_pos D) (B f m β col) μ := by
  classical
  intro B
  let o : Slots f m := .inl ⟨0, by omega⟩
  let F := planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) μ
  have hF : Measurable F := measurable_planeRetainedTest _ _ _
  have hb (x : Pos f m) : ‖F x‖ ≤ 1 := (norm_planeRetainedTest _ _ _ _).le
  let M (π : Equiv.Perm (Fin f)) := (B f m (β ∘ π) col).map
    (fun x => x ∘ Sum.map π.symm id)
  let a (π : Equiv.Perm (Fin f)) : ℂ := (π.sign : ℂ) / (f.factorial : ℂ)
  have hInt (π : Equiv.Perm (Fin f)) : (a π • M π).Integrable F := by
    letI := complexMeasure_isFiniteMeasure_variation (a π • M π)
    exact Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  let I := ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; B f m β col]
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ π, a π • M π]) = I
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun π _ => hInt π)]
  calc
    _ = ∑ _ : Equiv.Perm (Fin f), (f.factorial : ℂ)⁻¹ * I := by
      apply Finset.sum_congr rfl
      intro π _
      let R (x : Pos f m) := referenceUV_reanchor o
        (x ∘ π.sumCongr (Equiv.refl (Fin m)))
      let S (x : Pos f m) := x ∘ Sum.map π.symm id
      have hR : Measurable R := (referenceUV_reanchor_measurable o).comp
        (Measurable.of_eval fun i => measurable_pi_apply _)
      have hS : Measurable S := Measurable.of_eval fun i => measurable_pi_apply _
      have hMap : M π = (π.sign : ℂ) • (B f m β col).map (S ∘ R) := by
        change (B f m (β ∘ π) col).map S = _
        have hPerm : B f m (β ∘ π) col = (π.sign : ℂ) • (B f m β col).map R :=
          preparedMarkedSeed_fieldPermute D g c V hV hfin hf he hm β col π
        rw [hPerm, VectorMeasure.map_smul]
        congr 1
        ext E hE
        rw [VectorMeasure.map_apply _ hS hE, VectorMeasure.map_apply _ hR (hS hE),
          VectorMeasure.map_apply _ (hS.comp hR) hE]
        rfl
      have hPin (x : Pos f m) : S (R x) =
          referenceUV_reanchor ((π.sumCongr (Equiv.refl (Fin m))) o) x := by
        funext l
        cases l <;> simp [R, S, referenceUV_reanchor, Function.comp_def]
      have hFI : (B f m β col).Integrable (F ∘ (S ∘ R)) := by
        letI := complexMeasure_isFiniteMeasure_variation (B f m β col)
        exact Integrable.of_bound (hF.comp (hS.comp hR)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x => hb _)
      have hRead : (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; (B f m β col).map (S ∘ R)]) = I := by
        rw [VectorMeasure.integral_map (hS.comp hR) hF.aestronglyMeasurable hFI]
        exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x => by
          change F (S (R x)) = F x
          rw [hPin]
          exact planeRetainedTest_reanchor _ _ μ hμ _ x)
      letI := complexMeasure_isFiniteMeasure_variation (M π)
      letI := complexMeasure_isFiniteMeasure_variation ((B f m β col).map (S ∘ R))
      rw [integral_complex_smul_vectorMeasure _ _ _ hF hb, hMap,
        integral_complex_smul_vectorMeasure _ _ _ hF hb, hRead, ← mul_assoc]
      congr 1
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [a, h, div_eq_mul_inv]
    _ = I := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact_mod_cast (Nat.factorial_ne_zero f)

/-- On a conserving test, the unflipped marked seed read equals the signed
L4 receiver read. The normalized exterior average retains the same Fourier
value even when a permutation moves the first field pin. -/
theorem routeB_conservedMarkedSeed_eq_signedProjectedLeaf
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (μ : Slots f m → ReferenceSamplingPlane) (hμ : ∑ l, μ l = 0) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let P := packet7C3Parameters D
    let d := selectedPlaneDirections ∘ β
    planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      P (planeHalf_pos D) (B f m β col) d μ =
        (-1 : ℂ)^m * planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
          P (planeHalf_pos D) (routeB_projectedReceivingWord B β col) d μ := by
  intro B P d
  let read (M : VM f m) := planeLeafReadout (r := 0) (f := fun _ => f)
    (src := fun _ => m) (v := 0) P (planeHalf_pos D) M μ
  let U := routeB_projectedReceivingWord B β col
  have hRead : read (B f m β col) = read ((-1 : ℂ)^m • U) := by
    have hAvg := markedSeed_unflippedAverage_read D g c V hV hfin hf he hm β col μ hμ
    have hCharge := routeB_alternatingPreparedSeed_eq_signedReceiver D g c V hV hfin hf he hm β col
    exact hAvg.symm.trans (congrArg read hCharge)
  have hSmul : read ((-1 : ℂ)^m • U) = (-1 : ℂ)^m * read U := by
    letI := complexMeasure_isFiniteMeasure_variation U
    exact integral_complex_smul_vectorMeasure U _ _
      (measurable_planeRetainedTest P (planeHalf_pos D) μ)
      (fun x => (norm_planeRetainedTest P (planeHalf_pos D) μ x).le)
  let weight := ∏ l : Fin f, planeDerivFactor P (planeHalf_pos D) (μ (.inl l)) (d l)
  change weight * read (B f m β col) = (-1 : ℂ)^m * (weight * read U)
  rw [hRead, hSmul, mul_left_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
