-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceUVSourcePermutation
import all TiltedIsing.Impl.RG.RouteBReferencePhaseZeroTranslation
import TiltedIsing.Impl.RG.RouteBReferenceInitialNeutral
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge

/-! # Initial laws for the all-order reference admission -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem orderedSeed_sourceSymmetry
    (D : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hW : ∀ f m hf χ α (π : Equiv.Perm (Fin m)),
      W f m hf (χ ∘ π) α = (W f m hf χ α).map
        (fun x => x ∘ (Equiv.refl (Fin f)).sumCongr π)) :
    KernelChart.sourceSymmetry (routeBReferencePhaseZeroOrderedSource D b g c W) := by
  classical
  intro m e π
  let P (v : Fin (m+1) → CoefficientRgEdge) : PosWord :=
    (v 0, List.ofFn (v ∘ Fin.succ))
  change routeBReferencePhaseZeroOrderedSource D b g c W (P (e ∘ π)) =
    routeBReferencePhaseZeroOrderedSource D b g c W (P e)
  funext f a x
  unfold routeBReferencePhaseZeroOrderedSource
  split_ifs with hf ha
  · let S := nativeUVC3LatticeSlots f (m+1) hf.1
    let R := (Equiv.refl (Fin f)).sumCongr π
    let σ := (S.trans R).trans S.symm
    let root : Fin f := ⟨0, by omega⟩
    let y (v : Fin (m+1) → CoefficientRgEdge) (i : Fin (f+(m+1)-1+1)) :=
      Sum.elim x (anchor ∘ v) (S i) - x root
    let weight (t : Bool) (l : Fin 3) :=
      c l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
        ((infraredScale D.shell 0 : ℂ) * Weak51.packet9InitialDensity D g (if t then 1 else -1))
    let α := packet7C3SeedLabelEquiv D f (fun i => referenceTorus_jetToLabel (a i).1)
    let Ix := Σ n : ℕ, Fin n → CoefficientRgEdge
    let index (l : List CoefficientRgEdge) : Ix := ⟨l.length, l.get⟩
    let row (l : Ix) :=
      let y' i := Sum.elim x (anchor ∘ l.2) (nativeUVC3LatticeSlots f l.1 hf.1 i) - x root
      ((f.factorial : ℂ) * (l.1.factorial : ℂ) * (packet7C3SeedPhysicalFactor D f : ℂ)) *
        (∑ χ : Fin l.1 → Bool, (∏ i, weight (χ i) (l.2 i).2) *
          routeBReferenceMixedSample D f l.1 hf.1 b (W f l.1 hf.1 χ α) y')
    have hi (v : Fin (m+1) → CoefficientRgEdge) : index ((P v).1 :: (P v).2) = ⟨m+1, v⟩ := by
      have he : (P v).1 :: (P v).2 = List.ofFn v := List.ofFn_succ.symm
      rw [he]
      exact Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn v i)
    change row (index ((P (e ∘ π)).1 :: (P (e ∘ π)).2)) =
      row (index ((P e).1 :: (P e).2))
    rw [hi, hi]
    let M := (f.factorial : ℂ) * ((m+1).factorial : ℂ) *
      (packet7C3SeedPhysicalFactor D f : ℂ)
    let F (v : Fin (m+1) → CoefficientRgEdge) (χ : Fin (m+1) → Bool) :=
      (∏ i, weight (χ i) (v i).2) *
        routeBReferenceMixedSample D f (m+1) hf.1 b (W f (m+1) hf.1 χ α) (y v)
    change M * (∑ χ, F (e ∘ π) χ) = M * (∑ χ, F e χ)
    apply congrArg (M * ·)
    have hY : y (e ∘ π) = y e ∘ σ := by
      funext i
      have hSlots : S (σ i) = R (S i) := by simp [σ]
      simp only [y, Function.comp_apply, hSlots]
      cases h : S i <;> simp [R]
    let E : (Fin (m+1) → Bool) ≃ (Fin (m+1) → Bool) :=
      Equiv.piCongrLeft (fun _ => Bool) π
    apply Fintype.sum_equiv E (F (e ∘ π)) (F e)
    intro χ
    have hE : (E χ) ∘ π = χ := by
      funext i
      exact Equiv.piCongrLeft_apply_apply (fun _ => Bool) π χ i
    change (∏ i, weight (χ i) ((e ∘ π) i).2) *
      routeBReferenceMixedSample D f (m+1) hf.1 b (W f (m+1) hf.1 χ α) (y (e ∘ π)) =
      (∏ i, weight ((E χ) i) (e i).2) *
        routeBReferenceMixedSample D f (m+1) hf.1 b (W f (m+1) hf.1 (E χ) α) (y e)
    have hMeasure := (congrArg (fun x => W f (m+1) hf.1 x α) hE).symm.trans
      (hW f (m+1) hf.1 (E χ) α π)
    rw [hMeasure, hY, routeBReferenceMixedSample_sourcePermute]
    congr 1
    have hProd : (∏ i, weight (((E χ) ∘ π) i) ((e ∘ π) i).2) =
        ∏ i, weight ((E χ) i) (e i).2 :=
      Equiv.prod_comp π (fun i => weight ((E χ) i) (e i).2)
    rwa [hE] at hProd
  all_goals rfl

/-- The actual positive-source reference seed inherits source permutation
and translation symmetry from the pinned UV coefficients at every order. -/
theorem packet9RouteBReferenceAllOrderRun_initial_symmetry_and_translation
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : V.PinnedViaUV (physicalNativeShellChart A)) :
    let D := physicalKernelChart A false
    let X := packet9RouteBReferenceAllOrderRun A band g c V hfin
    KernelChart.sourceSymmetry X.initial ∧ SourceTranslation D.p X.initial := by
  intro D X
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  have hPerm f m hf χ α π r :=
    routeBReferenceOrders_sourcePermute_of_ViaUV G V f m hf χ α r π
      (fun χ' E => (hV f m hf χ' α r).2 E)
  have hW f m hf χ α π := routeBReferenceUVMeasure_sourcePermute_of_orders
    G g V f m hf χ α π (hfin f m hf χ α) (hfin f m hf (χ ∘ π) α) (hPerm f m hf χ α π)
  have hSym := orderedSeed_sourceSymmetry G band g (-c) W hW
  constructor
  · intro m e π
    funext n a x
    change (packet9RouteBReferenceAllOrderTaylorRun A band g (-c) V hfin).initial _ n a x =
      (packet9RouteBReferenceAllOrderTaylorRun A band g (-c) V hfin).initial _ n a x
    simp only [packet9RouteBReferenceAllOrderTaylorRun, routeBTaylorSeed,
      List.length_cons, List.length_ofFn, sourceRGRawNormalize]
    exact congrArg (fun U : Raw => (((m+1).factorial : ℂ)⁻¹) *
        ((1 + nativeStepRatio G g 0)⁻¹ ^ (n/2) * jetAntisymmetrize U n a x))
      (hSym m e π)
  · intro m e f t h n a x
    by_cases hNeutral : (∑ i, referenceFlavorCharge (a i).1) = 0
    · rw [jetWordMomentum_eq_zero_of_referenceFlavorNeutral D.p a hNeutral]
      have hChar : renormalizedLatticeCharacter 0 t = 1 := by
        simp [renormalizedLatticeCharacter, sourceMomentumDot]
      rw [hChar, mul_one]
      change (packet9RouteBReferenceAllOrderTaylorRun A band g (-c) V hfin).initial _ n a _ =
        (packet9RouteBReferenceAllOrderTaylorRun A band g (-c) V hfin).initial _ n a _
      simp only [packet9RouteBReferenceAllOrderTaylorRun, routeBTaylorSeed, List.length_cons,
        List.length_ofFn, sourceRGRawNormalize]
      congr 1
      simp only [jetAntisymmetrize]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      rw [show ((fun i => x i + t) ∘ π) = (fun i => (x ∘ π) i + t) from rfl,
        phaseZeroOrderedSource_translate G band g (-c) W m e f t h n (a ∘ π) (x ∘ π)]
    · have hZero (w : PosWord) (y : Fin n → Pt) : X.initial w n a y = 0 :=
        packet9RouteBReferenceAllOrderTaylorRun_initial_neutral A band g (-c) V hfin
          (RouteBReferenceOrders.neutral_of_pinnedViaUV hV) w n a y hNeutral
      rw [hZero, hZero, zero_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
