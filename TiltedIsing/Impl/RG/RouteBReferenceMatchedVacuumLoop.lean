-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedChildLeaf
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumLine
public import TiltedIsing.Impl.RG.RouteBReferencePlaneJetSum
public import TiltedIsing.Impl.RG.RouteBReferenceScalarFourierUnits
import TiltedIsing.Impl.Reference.PlaneDatumLattice

/-! # Normalized plane and sampled loop integrals at a common vacuum cut -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- On the common vacuum cut the flavour-matched lattice loop is the
plane loop summed over its jets. The child Fourier units cancel the
owner and field factorials, leaving the physical scalar square. -/
theorem vacuumMatchedLoop_eq_planeJetSum
    (D₀ : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1 / 2)
    {m : ℕ} (s : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2)
    (U : SelectedPlaneWords) (col : Fin (m+1) → Fin 3)
    (η : Fin (m+1) → ReferenceSamplingPlane) :
    let D := physicalNativeShellChart D₀
    let z := nativeStepRatio D g
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let owner (l : Fin (m+1)) := (s.sourceSlots l).1
    let root := owner 0
    let f v := (A.words v).length
    let n v := (item5AllocationSlots owner v).length
    let slots v := item5AllocationSlotsEquiv owner v
    let X (v : Fin (s.r+1)) (δ : Fin (s.fields v) → JetMultiIndex) (k : Fin (s.fields v)) :=
      ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,k⟩)).1, δ k)
    let W (v : Fin (s.r+1)) (δ : Fin (s.fields v) → JetMultiIndex) :=
      U (s.fields v) (s.sources v) (X v δ) (fun l => col (s.sourceSlots.symm ⟨v,l⟩))
    let κ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) η
    let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
    let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
    (∀ v δ, IsFiniteMeasure (W v δ).variation) →
    ∀ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let P := packet7InitialRadius D / 2
    let normalization := (((s.r+1).factorial : ℂ)⁻¹ * ∏ v, ((s.sources v).factorial : ℂ)) *
      jetKernelOneStepDatumNormalization (packet9RouteBVacuumDatum s).family
    let β v := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4) ∘ (A.words v).get
    normalization * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∫ k : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let t := referenceWickAngularMomentum ∘ G.routeMomenta
          (fun v => ∑ l, if owner l = v then η l else 0) k
        (∏ l, criticalComplexShells D z true j (ω l) (t l)) *
          ∏ v, ((f v).factorial : ℂ) / ((n v).factorial : ℂ) *
            (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
              ∑ δ : Fin (f v) → JetMultiIndex,
                let a k := routeBVacuumJetLegEquiv D (β v k, δ k)
                let ℓ := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ) ∘ (A.words v).get
                receiverLeaf D (U (f v) (n v) a (fun l => col ((slots v) l).val))
                  (selectedPlaneDirections ∘ a)
                  (Sum.elim (fun k => referenceWickCenterMomentum (jetLabelSign (β v k) • ℓ k))
                    (fun l => η ((slots v) l).val))) =
      (P : ℂ)^2 * selectedPlaneOccurrenceFactor s *
        ∑ δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex,
          planeRoutedReadoutTerm D g j A pick root χ ψ
            (fun v k => selectedPlaneDirections (X v (δ v) k)) s.sourceSlots
            (fun v => W v (δ v)) κ σ := by
  classical
  intro D z A pick owner root f n slots X W κ χ ψ hFin hc G P normalization β
  letI (v) (δ) : IsFiniteMeasure (W v δ).variation := hFin v δ
  have hχψ (l : Fin s.q) : χ (σ l) = ψ l := by simp [χ, ψ]
  have hCharge : retainedCharge (retainedVertex pick s.sourceSlots) κ =
      fun v => ∑ l, if owner l = v then η l else 0 := by
    funext v
    simp [retainedCharge, retainedVertex, κ, owner, Fintype.sum_sum_type]
    exact Finset.sum_congr rfl (fun l _ => by split <;> simp_all)
  let mm (k : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :=
    G.routeMomenta (fun v => ∑ l, if owner l = v then η l else 0) k
  let leaf (k : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane) v :=
    ∑ δ : Fin (s.fields v) → JetMultiIndex,
      receiverLeaf D (W v δ) (selectedPlaneDirections ∘ X v δ)
        (planeLegMomentum pick s.sourceSlots σ (mm k) κ v)
  let C v := ((s.fields v).factorial : ℂ) / ((s.sources v).factorial : ℂ) *
    (packet7C3SeedPhysicalFactor D (s.fields v) : ℂ)
  let H (k : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :=
    (∏ l, criticalComplexShells D z true j (ω l) (referenceWickAngularMomentum (mm k l))) * ∏ v, leaf k v
  have hLat (k : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
      (v : Fin (s.r+1)) :
      let p := mm k
      let t := referenceWickAngularMomentum ∘ p
      let ℓ := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ) ∘ (A.words v).get
      ((f v).factorial : ℂ) / ((n v).factorial : ℂ) * (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
        (∑ δ : Fin (f v) → JetMultiIndex,
          let a k := routeBVacuumJetLegEquiv D (β v k, δ k)
          receiverLeaf D (U (f v) (n v) a (fun l => col ((slots v) l).val)) (selectedPlaneDirections ∘ a)
            (Sum.elim (fun k => referenceWickCenterMomentum (jetLabelSign (β v k) • ℓ k))
              (fun l => η ((slots v) l).val))) = C v * leaf k v := by
    intro p t ℓ
    obtain ⟨hf, _⟩ := vacuumMatchedChildFieldCoordinates D s b w σ ω
      (fun _ => JetMultiIndex.zero) p η v
    obtain ⟨hn, _⟩ := vacuumMatchedChildSourceOrdinals s v
    have hc₀ : ((f v).factorial : ℂ) / ((n v).factorial : ℂ) * (packet7C3SeedPhysicalFactor D (f v) : ℂ) =
        C v := by
      change (((A.words v).length.factorial : ℂ) / ((item5AllocationSlots owner v).length.factorial : ℂ) *
        (packet7C3SeedPhysicalFactor D (A.words v).length : ℂ)) = C v
      rw [← hf, ← hn]
    rw [hc₀]
    exact congrArg (C v * ·) (vacuumMatchedChildLeafSum D s b w σ ω p η U col v)
  have hPlane := packet9RouteB_planeScalarMatching_sumJets D g j hz A pick root χ ψ s.sourceSlots
    κ σ hc hχψ W (fun v δ => selectedPlaneDirections ∘ X v δ)
  let Δ := ((packet7C3Parameters D).sqrtDisc : ℂ) / (P : ℂ)
  have hPlane' :
      (∑ δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex,
        planeRoutedReadoutTerm D g j A pick root χ ψ (fun v k => selectedPlaneDirections (X v (δ v) k))
          s.sourceSlots (fun v => W v (δ v)) κ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((P ^ 2 : ℝ) : ℂ)^s.r * (Δ ^ s.q * ∫ k, H k)) := by
    refine hPlane.trans ?_
    rw [card_ne_eq]
    congr 3
    apply integral_congr_ae
    filter_upwards with k
    simp only [hCharge]
    change (∏ l, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z j)
        (if χ (σ l) then 1 else -1)
        ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (mm k l)))) * ∏ v, leaf k v = H k
    unfold H
    congr 1
    apply Finset.prod_congr rfl
    intro l _
    have hχ : χ (σ l) = decide
        (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω l)) = 1) := by
      simp [χ]
    rw [hχ]
    exact vacuumPlaneLine_eq_sampled D₀ z j (ω l) (referenceWickAngularMomentum (mm k l))
  rw [hPlane']
  have hLeft :
      (∫ k : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let p := mm k
        let t := referenceWickAngularMomentum ∘ p
        (∏ l, criticalComplexShells D z true j (ω l) (t l)) *
          ∏ v, ((f v).factorial : ℂ) / ((n v).factorial : ℂ) *
            (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
              ∑ δ : Fin (f v) → JetMultiIndex,
                let a k := routeBVacuumJetLegEquiv D (β v k, δ k)
                let ℓ := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ) ∘ (A.words v).get
                receiverLeaf D (U (f v) (n v) a (fun l => col ((slots v) l).val))
                  (selectedPlaneDirections ∘ a)
                  (Sum.elim (fun k => referenceWickCenterMomentum (jetLabelSign (β v k) • ℓ k))
                    (fun l => η ((slots v) l).val))) = (∏ v, C v) * ∫ k, H k := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    dsimp only
    simp_rw [hLat k, Finset.prod_mul_distrib]
    simp only [H, Function.comp_apply]
    ring
  rw [hLeft]
  have hUnits : normalization * (∏ v, C v) = (P : ℂ)^2 * selectedPlaneOccurrenceFactor s *
      (((P ^ 2 : ℝ) : ℂ)^s.r * Δ^s.q) := by
    dsimp only [normalization, C, P, Δ]
    rw [mul_assoc]
    exact packet9RouteB_scalarFourierUnits D s
  linear_combination ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ∫ k, H k)) * hUnits

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
