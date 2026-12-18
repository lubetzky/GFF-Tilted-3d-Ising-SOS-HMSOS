-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSortedCutMatchingSum
public import TiltedIsing.Impl.RG.RouteBReferenceReceiverLoopExchange
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The lattice receiver action expanded into guarded matching terms -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem continuous_routedSlotMomenta
    {X : Type*} [TopologicalSpace X] {q f : ℕ} (σ : Equiv.Perm (Fin q))
    (u : Fin f → ℝ × ℝ) (M : X → Fin q → ℝ × ℝ)
    (hM : ∀ i, Continuous (fun k => M k i)) (i : Fin (q+q+f)) :
    Continuous fun k => routedSlotMomenta σ (M k) u i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [routedSlotMomenta, Fin.append_left, Function.comp_apply] using hM (σ.symm i)
    · simpa only [routedSlotMomenta, Fin.append_left, Fin.append_right] using hM i
  · simpa only [routedSlotMomenta, Fin.append_right] using continuous_const (y := u i)

/-- Expanding each alternated child action in a connected lattice loop gives
exactly the guarded word rows used in the retained-datum comparison. The
same line colours, exterior permutation and ordered source slots occur on
both sides. -/
theorem routeB_connectedLatticeLoop_eq_sum_guardedWords
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ < 1)
    {r m : ℕ} {src : Fin (r+1) → ℕ}
    (L : JetKernelOneStepColorDatum (r+1)) (keep : Fin m ≃ Σ v, Fin (src v))
    (ext : Equiv.Perm (Fin L.external)) (α : Fin L.external → Fin 4)
    (u : Fin L.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (τ : Equiv.Perm (Fin L.pairs)) (ω : Fin L.pairs → Fin 2)
    (hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤) :
    let D := physicalNativeShellChart D₀
    let G := diracWickConnectedIncidence 0 L.family.blackVertex L.family.whiteVertex τ hc
    let a := L.family.wickCenterCharges τ D.shell.p ω α u +
      fun v => referenceWickCenterMomentum (∑ l, if (keep l).1 = v then η l else 0)
    let raw v := routedSlotLabels τ ω α ∘ (L.family.words v).get
    let valid v := L.mask v (fun l => (raw v l, JetMultiIndex.zero)) ∧
      (∑ l, referenceFlavorCharge (raw v l)) = 0
    let lab v l := raw v (Fin.cast (L.length v).symm l)
    let C := ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r *
      (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ L.pairs)
    let Loop := {i : Fin L.pairs // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane
    let W (k : Loop) := ∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω i)
      (referenceWickAngularMomentum (G.routeMomenta a k i))
    let μ (v : Fin (r+1)) (k : Loop) : Slots (L.degree v+2) (src v) → Plane :=
      Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (lab v l) •
        routedSlotMomenta τ (referenceWickAngularMomentum ∘ G.routeMomenta a k) u
          (L.family.routedSlotsEquiv L.degree L.length ⟨v,l⟩)))
        (fun l => referenceWickCenterMomentum (η (keep.symm ⟨v,l⟩)))
    (L.family.wickSign * (τ.sign : ℂ) * (ext.sign : ℂ)) * C *
      (∫ k, W k * ∏ v, if valid v then receiverAction D U
        (fun l => col (keep.symm ⟨v,l⟩)) (planeColourOfLabel D ∘ lab v) (μ v k) else 0) =
      ∑ i : ∀ v, Equiv.Perm (Fin (L.degree v+2)) × ReceiverLegs (L.degree v+2),
        routeB_latticeGuardedMatchingTerm D g j L (fun v => (i v).2) (fun v => (i v).1.symm)
          keep ext α u η U col τ ω := by
  intro D G a raw valid lab C Loop W μ
  have hμ (v : Fin (r+1)) : Continuous (μ v) := by
    apply continuous_pi
    intro l
    rcases l with l | l
    · change Continuous fun k => referenceWickCenterMomentum (jetLabelSign (lab v l) •
        routedSlotMomenta τ (referenceWickAngularMomentum ∘ G.routeMomenta a k) u
          (L.family.routedSlotsEquiv L.degree L.length ⟨v,l⟩))
      have hAngular (i : Fin L.pairs) :
          Continuous fun k : Loop => referenceWickAngularMomentum (G.routeMomenta a k i) := by
        have h := referencePairCoordinates.continuous.comp
          (((continuous_routeMomenta G a i).neg).const_smul (2 * Real.pi))
        convert h using 1 <;> rfl
      have hMom := continuous_routedSlotMomenta τ u
        (fun k : Loop => referenceWickAngularMomentum ∘ G.routeMomenta a k) hAngular
        (L.family.routedSlotsEquiv L.degree L.length ⟨v,l⟩)
      have h := (referencePairCoordinates.symm.continuous.comp
        (hMom.const_smul (jetLabelSign (lab v l)))).const_smul (-(2 * Real.pi)⁻¹)
      convert h using 1 <;> rfl
    · exact continuous_const
  have hExp := routeB_sampledLoop_expandReceiverActions D₀ (nativeStepRatio D g) j hz G a ω
    (fun v => L.degree v+2) src U (fun v l => col (keep.symm ⟨v,l⟩))
    (fun v => planeColourOfLabel D ∘ lab v) valid μ hμ
  dsimp only at hExp
  let S := (L.family.wickSign * (τ.sign : ℂ) * (ext.sign : ℂ)) * C
  refine Eq.trans (congrArg (S * ·) (Eq.trans ?_ hExp)) ?_
  · simp only [volume_pi]
    apply routeB_loopIntegral_eq_of_same_integrand
    funext k
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : valid v <;> simp only [hv, ite_true, ite_false, D]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let ok (v : Fin (r+1)) := valid v ∧ (fun l => ((i v).2 l).1) = (planeColourOfLabel D ∘ lab v) ∘ (i v).1
  have hGuard : (∀ v, ok v) ↔ ∀ v,
      (∀ l, ((i v).2 ((i v).1.symm l)).1 = planeColourOfLabel D (lab v l)) ∧ valid v := by
    constructor
    · intro h v
      refine ⟨fun l => ?_, (h v).1⟩
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun (h v).2 ((i v).1.symm l)
    · intro h v
      refine ⟨(h v).2, funext fun l => ?_⟩
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (h v).1 ((i v).1 l)
  unfold routeB_latticeGuardedMatchingTerm
  dsimp only
  rw [dite_eq_left hc]
  split
  · rename_i hl
    have ok' := hGuard.mpr hl
    let c : ℂ := ∏ v, (Equiv.Perm.sign (i v).1 : ℂ)
    let F (k : Loop) := ∏ v,
      receiverLeaf D (U (L.degree v+2) (src v) (i v).2 (fun l => col (keep.symm ⟨v,l⟩)))
        (selectedPlaneDirections ∘ (i v).2) (μ v k ∘ Equiv.sumCongr (i v).1 (Equiv.refl (Fin (src v))))
    have hPull :
        (∫ k : Loop, W k * (c * F k)) = c * ∫ k : Loop, W k * F k := by
      simp only [mul_left_comm (W _) c, integral_const_mul]
    have hRead : (∫ k : Loop, W k * F k) =
        routeB_orderedLatticeMatchingRead D g j L (fun v => (i v).2) (fun v => (i v).1.symm.symm)
          keep τ ω α u η U col hc := by
      unfold routeB_orderedLatticeMatchingRead
      simp only [volume_pi]
      apply routeB_loopIntegral_eq_of_same_integrand
      funext k
      apply congrArg (W k * ·)
      refine Finset.prod_congr rfl fun v _ => ?_
      apply congrArg (receiverLeaf D
        (U (L.degree v+2) (src v) (i v).2 (fun l => col (keep.symm ⟨v,l⟩)))
        (selectedPlaneDirections ∘ (i v).2))
      funext l
      rcases l with l | l <;> rfl
    have hProd : (((∏ v, Equiv.Perm.sign (i v).1.symm : ℤˣ) : ℤ) : ℂ) = c := by
      simp only [c, Equiv.Perm.sign_symm, Units.coe_prod, Int.cast_prod]
    simp only [Finset.prod_mul_distrib]
    calc
      _ = S * (∫ k : Loop, W k * (c * F k)) := by
        apply congrArg (S * ·)
        simp only [volume_pi]
        apply routeB_loopIntegral_eq_of_same_integrand
        funext k
        apply congrArg (W k * ·)
        apply congrArg₂ (· * ·)
        · refine Finset.prod_congr rfl fun v _ => ?_
          split
          · rfl
          · rename_i hFalse
            exact (hFalse (ok' v)).elim
        · rfl
      _ = _ := by
        rw [hPull, hRead, hProd]
        dsimp only [S, C]
        ac_rfl
  · rename_i hl
    obtain ⟨v, hv⟩ := not_forall.mp (fun h => hl (hGuard.mp h))
    calc
      _ = S * (∫ _ : Loop, (0 : ℂ)) := by
        apply congrArg (S * ·)
        simp only [volume_pi]
        apply routeB_loopIntegral_eq_of_same_integrand
        funext k
        apply mul_eq_zero_of_right
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        split
        · rename_i hTrue
          exact (hv hTrue).elim
        · exact zero_mul _
      _ = _ := by rw [integral_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
