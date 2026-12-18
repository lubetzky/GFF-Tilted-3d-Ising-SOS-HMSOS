-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeedHigherOrdinary
public import TiltedIsing.Impl.RG.RouteBReferenceSeedQuadratic

/-! # The all-order shell-zero comparison -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

/-- The all-order UV plane seed satisfies the shell-zero Fourier clause
 in both reciprocal sectors. The cold threshold is chosen before
the field degree, source length and Fourier tests. -/
theorem packet9RouteBReferenceSeed_hasSum_on_selected
    (support ρ : ℝ) (hSupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ ≤ R →
        ∀ (bandwidth : ℝ), 0 < bandwidth → 2 * bandwidth < Real.pi →
        ∀ (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        (hfin : ∀ f n hf θ a, (∑' r, (((g : ℂ) / (packet7C3Parameters D).discriminant)^r •
            V f n hf θ a r).variation Set.univ) ≠ ⊤) →
        V.PinnedViaUV D →
        ∀ (n : ℕ) (col : Fin n → Fin 3) f (hf : 2 ≤ f), Even f →
        ∀ (χ τ : Fin f → Bool) (p : Fin f → ℝ × ℝ) (η : Fin n → ℝ × ℝ),
        let α l := ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1
        let z := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ i, η i
        let Z := packet9RouteBReferenceAllOrderTaylorRun A bandwidth g c V hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
        let U : SelectedPlaneWords := fun f n β col =>
          ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
            (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
              (fun x => x ∘ Sum.map π.symm id)
        let μ := Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l))
          (referenceWickCenterMomentum ∘ η)
        let slots := nativeUVC3LatticeSlots f n hf
        (∑ l, referenceFlavorCharge (α l)) = 0 →
        (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell 0) →
        (∀ l, ‖η l‖ ≤ bandwidth) → InfraredReciprocalMomentum z →
        HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) =>
          let x := y.2.val ∘ slots.symm
          let e := fun l => (selectedPatchFourierCoord (x (.inr l)), col l)
          Q.sourcePrepared 0 (List.ofFn e) f (fun l => (α l, y.1 l)) (x ∘ Sum.inl) *
            (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
            ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x (.inr l))))
          (if z = 0 then ((f.factorial : ℂ) / n.factorial) * (packet7C3SeedPhysicalFactor D f : ℂ) *
            ∑ δ : Fin f → JetMultiIndex,
              let β := fun l => ((χ l, τ l), δ l)
              receiverLeaf D (U f n β col) (selectedPlaneDirections ∘ β) μ
           else 0) := by
  classical
  obtain ⟨S₁, hS₁, H₁⟩ :=
    packet9RouteBReferenceSeed_hasSum_higherOrdinary_on_selected support ρ hSupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ :=
    packet9RouteBReferenceSeed_hasSum_quadraticOrdinary_on_selected support ρ hSupport hρ
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs
  obtain ⟨R₁, hR₁, hHigher⟩ := H₁ P (hs.trans (min_le_left _ _))
  obtain ⟨R₂, hR₂, hQuadratic⟩ := H₂ P (hs.trans (min_le_right _ _))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  intro i g hg bandwidth hbw hbwπ c V A D hfin hPin n col f hf he χ τ p η
  cases n with
  | succ n =>
    intro α z Z Q B U μ slots hCharge hBand hη hRec
    exact packet9RouteBReferenceSeed_hasSum_positive A bandwidth g c V hfin hf he
      (by omega) col χ τ p η hbw hbwπ hPin hCharge hBand hη hRec
  | zero =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have hf' : f = k + 2 := hk.trans (Nat.add_comm _ _)
    clear hk
    subst f
    have hCol : col = Fin.elim0 := Subsingleton.elim _ _
    have hMom : η = Fin.elim0 := Subsingleton.elim _ _
    subst col
    subst η
    intro α z Z Q B U μ slots hCharge hBand _ hRec
    have hRec' : InfraredReciprocalMomentum (∑ l, infraredPhysicalMomenta D.shell.p α p l) := by
      simpa only [z, Finset.sum_of_isEmpty, add_zero] using hRec
    dsimp only [z]
    simp only [Finset.sum_of_isEmpty, add_zero, List.ofFn_zero, Finset.prod_of_isEmpty,
      mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hk : k = 0
    · subst k
      exact hQuadratic i g (hg.trans (min_le_right _ _)) bandwidth c V hfin hPin χ τ p
        hCharge hBand hRec'
    · exact hHigher i g (hg.trans (min_le_left _ _)) bandwidth c V hfin hPin k hk he χ τ p
        hCharge hBand hRec'

/-- At the UV seed, ordinary kinetic preparation and the exterior
pushforwards preserve finite variation at every field degree and
ordered source length. -/
theorem packet9RouteBReferenceSeed_prepared_finite
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (f n : ℕ) (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let U := ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
      (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)
    IsFiniteMeasure (B f n β col).variation ∧ IsFiniteMeasure U.variation := by
  classical
  intro B U
  have hB (a : Fin f → SelectedPlaneLeg) : IsFiniteMeasure (B f n a col).variation := by
    let V₀ := packet9RouteBReferencePlaneSeed D g c V hfin f n a col
    have : IsFiniteMeasure V₀.variation :=
      packet9RouteBReferencePlaneSeed_finite D g c V hfin f n a col
    let z : ℂ := (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2)
    have : IsFiniteMeasure (z • V₀).variation := by rw [VectorMeasure.variation_smul]; infer_instance
    let C : VectorMeasure (Pos f n) ℂ :=
      match f, n, a, col with
      | 2, 0, a, _ => VectorMeasure.dirac 0 (∑ j : Fin 2,
          if (fun k => (a k).1) = nativePositionLocalPairColors (a 0).1.1 ∧
              selectedPlaneDirections (a 0) = [] ∧ selectedPlaneDirections (a 1) = [j]
          then nativePositionKineticContacts D g 0 0
            (nativePositionKineticLabel (a 0).1.1 j)
          else 0)
      | _, _, _, _ => 0
    have : IsFiniteMeasure C.variation := by
      dsimp only [C]
      split
      · infer_instance
      · rw [VectorMeasure.variation_zero]; infer_instance
    change IsFiniteMeasure (z • V₀ - C).variation
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  refine ⟨hB β, ?_⟩
  let M (π : Equiv.Perm (Fin f)) :=
    ((π.sign : ℂ) / (f.factorial : ℂ)) •
      (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)
  have hM (π) : IsFiniteMeasure (M π).variation := by
    let := hB (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2))
    have : IsFiniteMeasure ((B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2),
        (β (π l)).2)) col).map (fun x => x ∘ Sum.map π.symm id)).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    dsimp only [M]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have : IsFiniteMeasure (∑ π, (M π).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun π _ => (hM π).measure_univ_lt_top
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ M)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
