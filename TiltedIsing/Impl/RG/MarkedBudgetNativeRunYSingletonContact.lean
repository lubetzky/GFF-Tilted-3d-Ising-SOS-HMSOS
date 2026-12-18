-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingTests
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import all TiltedIsing.Impl.RG.DensityPhysicalUnitMemory
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceProjectionTransport

/-! # The physical singleton contact in absolute positions -/

public section

namespace TiltedIsing.Impl.RG

open Classical Packet3

private theorem sourceLocal_zeroJet_rows (e : CoefficientRgEdge) (K : Raw)
    (hK : SourceRGRawExteriorField K) (v w : Fin 4) (x : Fin 2 → Pt) :
    let a : Fin 2 → JetLeg := ![(v, JetMultiIndex.zero), (w, JetMultiIndex.zero)]
    sourceLocal e (sourceRGRawBilinearReadout K) 2 a x =
      if x = fun _ => anchor e then ∑' y, K 2 a y else 0 := by
  intro a
  let L := sourceRGRawBilinearReadout K
  have hBlackWhite (i j : Fin 2) (x : Fin 2 → Pt) :
      sourceLocal e L 2 ![(jetBlackLabel i, JetMultiIndex.zero),
        (jetWhiteLabel j, JetMultiIndex.zero)] x =
      if x = fun _ => anchor e then L i j else 0 := by
    let s : Fin 2 → Pt := fun t => x t - anchor e
    have hx : (fun t => s t + anchor e) = x := funext fun t => sub_add_cancel _ _
    have hs : s = 0 ↔ x = fun _ => anchor e := by
      simp only [s, funext_iff, Pi.zero_apply, sub_eq_zero]
    have ha : (fun t => ((![jetBlackLabel i, jetWhiteLabel j] : Fin 2 → Fin 4) t,
        JetMultiIndex.zero)) =
        ![(jetBlackLabel i, JetMultiIndex.zero), (jetWhiteLabel j, JetMultiIndex.zero)] := by
      funext t
      fin_cases t <;> rfl
    simpa only [ha, hx, hs] using item5_sourceLocal_coefficient e L i j s
  by_cases hv : v.val % 2 = 0
  · by_cases hw : w.val % 2 = 0
    · have hc : (∑ t, jetKernelOneStepColorCharge (a t)) ≠ 0 := by
        simp [a, Fin.sum_univ_two, jetKernelOneStepColorCharge, hv, hw]
      simp only [hK.2 _ _ _ hc, tsum_zero, ite_self]
      exact (sourceLocal_exteriorField e L).2 2 a x hc
    · have hv' : v = jetBlackLabel (infraredLabelFlavor v) := by fin_cases v <;> first | rfl | contradiction
      have hw' : w = jetWhiteLabel (infraredLabelFlavor w) := by fin_cases w <;> first | rfl | contradiction
      simpa only [a, L, ← hv', ← hw', sourceRGRawBilinearReadout] using
        hBlackWhite (infraredLabelFlavor v) (infraredLabelFlavor w) x
  · by_cases hw : w.val % 2 = 0
    · have hv' : v = jetWhiteLabel (infraredLabelFlavor v) := by fin_cases v <;> first | rfl | contradiction
      have hw' : w = jetBlackLabel (infraredLabelFlavor w) := by fin_cases w <;> first | rfl | contradiction
      let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      let τ : (Fin 2 → Pt) ≃ (Fin 2 → Pt) := Equiv.arrowCongr σ.symm (Equiv.refl _)
      let b : Fin 2 → JetLeg := ![(w, JetMultiIndex.zero), (v, JetMultiIndex.zero)]
      have hab : b ∘ σ = a := by funext t; fin_cases t <;> rfl
      have ht (y : Fin 2 → Pt) : τ y = y ∘ σ := by
        funext t
        simp [τ]
      have hx : x ∘ σ = (fun _ => anchor e) ↔ x = fun _ => anchor e := by
        constructor
        · intro hx
          funext t
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hx (σ.symm t)
        · rintro rfl
          rfl
      have hs : (σ.sign : ℂ) = -1 := by simp [σ]
      have hσx : (x ∘ σ) ∘ σ = x := by
        funext t
        simp [Function.comp_def, σ]
      have h := (sourceLocal_exteriorField e L).1 2 b (x ∘ σ) σ
      rw [hab, hσx, hs, neg_one_mul] at h
      have hSum : (∑' y, K 2 a y) = -(∑' y, K 2 b y) := by
        rw [← τ.tsum_eq (K 2 a)]
        simp_rw [ht, ← hab, hK.1 2 b _ σ, hs, neg_one_mul, tsum_neg]
      rw [hSum]
      have hCanonical : sourceLocal e L 2 b (x ∘ σ) =
          if x ∘ σ = (fun _ => anchor e) then (∑' y, K 2 b y) else 0 := by
        simpa only [b, L, ← hv', ← hw', sourceRGRawBilinearReadout] using
          hBlackWhite (infraredLabelFlavor w) (infraredLabelFlavor v) (x ∘ σ)
      rw [hCanonical] at h
      by_cases hsite : x = fun _ => anchor e
      · rw [ite_eq_left (hx.mpr hsite)] at h
        rw [ite_eq_left hsite]
        exact h
      · rw [ite_eq_right (fun h => hsite (hx.mp h))] at h
        rw [ite_eq_right hsite]
        simpa only [neg_zero] using h
    · have hc : (∑ t, jetKernelOneStepColorCharge (a t)) ≠ 0 := by
        simp [a, Fin.sum_univ_two, jetKernelOneStepColorCharge, hv, hw]
      simp only [hK.2 _ _ _ hc, tsum_zero, ite_self]
      exact (sourceLocal_exteriorField e L).2 2 a x hc

/-- Restoring the normalized untrimmed black–white readout to the 
remainder is exactly restoration of the missing zero-jet contact. -/
theorem physicalSourceR_add_contact_eq_restoreMarkedRepresentative
    (D : KernelChart) (j : ℕ) (e : CoefficientRgEdge) (K : Raw)
    (hK : SourceRGRawExteriorField K) :
    sourceRGRawAdd (D.sourceR j e K) (sourceLocal e (sourceRGRawBilinearReadout K)) =
      sourceRGRawRestoreMarkedRepresentative (anchor e) K
        (fun n α x => D.sourceR j e K n α (fun i => x i + anchor e)) := by
  funext n α x
  have hx : (fun i => x i - anchor e + anchor e) = x := funext fun i => sub_add_cancel _ _
  simp only [sourceRGRawAdd, sourceRGRawRestoreMarkedRepresentative, hx]
  congr 1
  by_cases hn : n = 2
  · subst n
    by_cases ho : jetWordOrder α = 0
    · have ha : α = ![((α 0).1, JetMultiIndex.zero), ((α 1).1, JetMultiIndex.zero)] := by
        simp only [jetWordOrder, Fin.sum_univ_two] at ho
        have h0 := (JetMultiIndex.order_eq_zero_iff (α 0).2).mp (by omega)
        have h1 := (JetMultiIndex.order_eq_zero_iff (α 1).2).mp (by omega)
        funext i
        fin_cases i
        · exact Prod.ext rfl h0
        · exact Prod.ext rfl h1
      rw [ha]
      have hz (y : Fin 2 → Pt) : D.sourceR j e K 2
          ![((α 0).1, JetMultiIndex.zero), ((α 1).1, JetMultiIndex.zero)] y = 0 := by
        let a : Fin 2 → Fin 4 := ![(α 0).1, (α 1).1]
        have hα : (fun i => (a i, JetMultiIndex.zero)) =
            ![((α 0).1, JetMultiIndex.zero), ((α 1).1, JetMultiIndex.zero)] := by
          funext i
          fin_cases i <;> rfl
        rw [← hα]
        exact sourceR_zeroDerivative D j e K a y
      have hzOrder : jetWordOrder
          ![((α 0).1, JetMultiIndex.zero), ((α 1).1, JetMultiIndex.zero)] = 0 := by
        simp [jetWordOrder, Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero]
      simp only [true_and, hzOrder, hz, tsum_zero, sub_zero]
      exact sourceLocal_zeroJet_rows e K hK _ _ x
    · rw [ite_eq_right (fun h => ho h.2.1)]
      apply item5_sourceLocal_eq_zero_of_unsupported
      intro h
      apply ho
      unfold jetWordOrder
      exact Finset.sum_eq_zero (fun i _ => by
        have hi := congrFun h.1 i
        rw [hi]
        rfl)
  · rw [ite_eq_right (fun h => hn h.1)]
    exact dite_eq_right hn

end TiltedIsing.Impl.RG
