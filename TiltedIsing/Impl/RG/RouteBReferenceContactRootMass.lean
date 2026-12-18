-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySampledUnitRootMass
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
import all TiltedIsing.Impl.RG.RouteBReferenceSingletonRestore
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import all TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import Mathlib.Tactic

/-! # The coincident zero-jet root mass -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

private theorem contractionRoot_comp_norm {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : CoefficientRgEdge)
    (r : JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k : ℕ, JetKernelOneStepColorDatum (k+2)))
    (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
    ‖orderedFieldRoot g U [e] (.inr r) 2 (a ∘ π) (x ∘ π)‖ =
      ‖orderedFieldRoot g U [e] (.inr r) 2 a x‖ := by
  have hsign : ‖(π.sign : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp π.sign.isUnit with h | h <;> simp [h]
  rcases r with d | ⟨k,d⟩
  · simp only [orderedFieldRoot, sourceRGRawColorContraction_comp, norm_mul, hsign, one_mul]
  · simp only [orderedFieldRoot, allocate_singleton_eq_sum_update, sourceRGRawColorContraction_comp,
      ← Finset.mul_sum, norm_mul, hsign, one_mul]

private theorem branchRoot_translate_norm {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3)
    (k : ℕ) (d : JetKernelOneStepColorDatum (k+2))
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    ‖orderedFieldRoot g U [(selectedPatchFourierCoord t,e)] (.inr (.inr ⟨k,d⟩)) n a x‖ =
      ‖orderedFieldRoot g U [(0,e)] (.inr (.inr ⟨k,d⟩)) n a (fun l => x l-t)‖ := by
  classical
  let w : CoefficientRgEdge := (selectedPatchFourierCoord t,e)
  let y (l : Fin n) := x l - t
  let c := renormalizedLatticeCharacter (jetWordMomentum p a) t
  have hc : ‖c‖ = 1 := renormalizedLatticeCharacter_norm _ _
  let F (edge : CoefficientRgEdge) (l : Fin (k+2)) :=
    sourceRGRawColorContraction g (k+2) d (Function.update (fun _ => U []) l (U [edge]))
  have h (l : Fin (k+2)) : F w l n a x = F (0,e) l n a y * c := by
    have hChild (i : Fin (k+2)) : SourceRGRawTranslates p t
        (Function.update (fun _ => U []) l (U [w]) i)
        (Function.update (fun _ => U []) l (U [(0,e)]) i) := by
      by_cases hi : i = l
      · subst i
        simpa only [Function.update_self, List.map_cons, List.map_nil, physicalT2ShiftEdge, zero_add]
          using hCov t [(0,e)]
      · simpa only [Function.update_of_ne hi, List.map_nil] using hCov t []
    have hEq := sourceRGRawColorContraction_translate g t d hChild n a y
    simpa only [y, sub_add_cancel] using hEq
  change ‖orderedFieldRoot g U [w] (.inr (.inr ⟨k,d⟩)) n a x‖ =
    ‖orderedFieldRoot g U [(0,e)] (.inr (.inr ⟨k,d⟩)) n a y‖
  simp only [orderedFieldRoot, allocate_singleton_eq_sum_update]
  change ‖((k+2).factorial : ℂ)⁻¹ * ∑ l, F w l n a x‖ =
    ‖((k+2).factorial : ℂ)⁻¹ * ∑ l, F (0,e) l n a y‖
  simp only [h, ← Finset.sum_mul, norm_mul, hc, mul_one]

private theorem contractionRoot_translate_norm {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U) (e : Fin 3)
    (r : JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k : ℕ, JetKernelOneStepColorDatum (k+2)))
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    ‖orderedFieldRoot g U [(selectedPatchFourierCoord t,e)] (.inr r) n a x‖ =
      ‖orderedFieldRoot g U [(0,e)] (.inr r) n a (fun l => x l-t)‖ := by
  rcases r with d | ⟨k,d⟩
  · have h := sourceRGRawColorContraction_translate g t d.datum
      (fun _ => hCov t [(0,e)]) n a (fun l => x l-t)
    simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, zero_add, sub_add_cancel] at h
    simp only [orderedFieldRoot, h, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  · exact branchRoot_translate_norm g U hCov e k d n a x t

private theorem contractionRoot_flavorVanishing {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p)
    (hg : ∀ l m, g.value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (U : SourceWord → Raw)
    (hU : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → U w n a x = 0)
    (e : CoefficientRgEdge)
    (r : JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k : ℕ, JetKernelOneStepColorDatum (k+2)))
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    orderedFieldRoot g U [e] (.inr r) n a x = 0 := by
  rcases r with d | ⟨k,d⟩
  · exact rawColorContraction_flavorVanishing g hg d.datum _ (fun _ => hU [e]) n a x ha
  · unfold orderedFieldRoot allocate
    have hTerm (l : Fin [e].length → Fin (k+2)) :
        sourceRGRawColorContraction g (k+2) d (fun i => U (subword [e] l i)) n a x = 0 :=
      rawColorContraction_flavorVanishing g hg d _ (fun i => hU (subword [e] l i)) n a x ha
    simp only [hTerm, mul_zero, Finset.sum_const_zero]

/-- The centered outgoing weight vanishes at the coincident quadratic
zero jet. The absolute local series supplies its missing root mass. -/
theorem Item5PrimitivePrefix.contractionRoots_contact_summable_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hρ : 0 < ρ) (hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1/2)
    (hOrd : X.sourcePrepared j [] = V.value)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖)
    (hPair : ∀ l m, (X.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (hPrep : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → X.sourcePrepared j w n a x = 0)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    Summable fun z : Pt ×
        (JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k, JetKernelOneStepColorDatum (k+2))) =>
      ‖orderedFieldRoot (X.paired j) (X.sourcePrepared j)
        [(selectedPatchFourierCoord z.1,e)] (.inr z.2) 2 (fun l => (a l, JetMultiIndex.zero)) x‖ := by
  let U := X.sourcePrepared j
  by_cases ha : (∑ i, referenceFlavorCharge (a i)) = 0
  · obtain ⟨i,π,rfl⟩ := referenceQuadraticLabels_cases a ha
    have h := X.bilinearRead_roots_summable_of_discMass j G hρ hReserve V hV hSmall
      (0,e) i i hOrd hDisc
    let f (z : Pt × (JetKernelOneStepCanonicalSelfIndex ⊕
        (Σ k, JetKernelOneStepColorDatum (k+2)))) : (Fin 2 → Pt) × OrderedFieldRoot :=
      (fun l => (x (π.symm l) - z.1) - anchor (0,e), .inr z.2)
    have hf : Function.Injective f := by
      intro z u he
      have hpos := congrFun (congrArg (fun v : (Fin 2 → Pt) × OrderedFieldRoot => v.1) he) 0
      change (x (π.symm 0) - z.1) - anchor (0,e) = (x (π.symm 0) - u.1) - anchor (0,e) at hpos
      have ht : z.1 = u.1 := neg_inj.mp (add_left_cancel (by
        simpa only [sub_eq_add_neg] using sub_left_inj.mp hpos))
      exact Prod.ext ht (Sum.inr.inj (congrArg (fun v : (Fin 2 → Pt) × OrderedFieldRoot => v.2) he))
    refine (h.comp_injective hf).congr fun z => ?_
    rw [contractionRoot_translate_norm (X.paired j) U hCov e z.2 2 _ x z.1]
    have hperm := contractionRoot_comp_norm (X.paired j) U (0,e) z.2
      (fun l => (jetQuadraticLabels i l, JetMultiIndex.zero)) (fun l => x (π.symm l)-z.1) π
    have hpos : (fun l => x (π.symm l) - z.1) ∘ π = fun l => x l-z.1 := by
      funext l
      change x (π.symm (π l)) - z.1 = x l - z.1
      rw [Equiv.symm_apply_apply]
    have hlabels : (fun l => (jetQuadraticLabels i l, JetMultiIndex.zero)) ∘ π =
        fun l => ((jetQuadraticLabels i ∘ π) l, JetMultiIndex.zero) := rfl
    rw [hpos, hlabels] at hperm
    simp only [Function.comp_apply, jetQuadraticLabels] at hperm
    change ‖orderedFieldRoot (X.paired j) U [(0,e)] (.inr z.2) 2
        (fun l => ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero))
        (fun l => (x (π.symm l)-z.1) - anchor (0,e) + anchor (0,e))‖ = _
    simp only [sub_add_cancel]
    exact hperm.symm
  · exact summable_zero.congr fun z => by
      rw [contractionRoot_flavorVanishing (X.paired j) hPair U hPrep
        (selectedPatchFourierCoord z.1,e) z.2 2 _ x ha, norm_zero]

end TiltedIsing.Impl.RG.Packet3
