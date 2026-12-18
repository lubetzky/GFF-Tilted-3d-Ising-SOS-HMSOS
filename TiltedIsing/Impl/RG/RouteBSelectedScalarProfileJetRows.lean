-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileRegroup
public import TiltedIsing.Impl.RG.RouteBSelectedMatchingRead
import TiltedIsing.Impl.RG.RouteBReferencePlaneJetSum

/-! # Signed jet sums on a common scalar profile matching -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Keep the ordered allocation, slot colours and matching fixed while summing all
incoming jet assignments in the scalar profile read. -/
@[expose] noncomputable def routeBScalarProfileJetRow
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (profile : ℂ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (σ : Equiv.Perm (Fin s.q)) : ℂ :=
  let A := selectedPlaneOccurrenceFamily s
  let β v (δ : Fin (s.fields v) → JetMultiIndex) l := ((s.legs v l).1, δ l)
  (profile * (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
    selectedPlaneOccurrenceFactor s * A.wickSign)) *
    ∑ δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex,
      planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s)
        (selectedPlaneWhiteColour s) (fun v => selectedPlaneDirections ∘ β v (δ v))
        s.sourceSlots
        (fun v => U (s.fields v) (s.sources v) (β v (δ v))
          (fun i => col (s.sourceSlots.symm ⟨v,i⟩))) κ σ

/-- On a common scalar pick and matching, the signed conserved predecessor leaf
comparison passes through the jet sum and the routed integral. The per-vertex
source signs multiply to one minus sign per ordered source of the allocation. -/
theorem routeB_scalarProfileJetRow_eq_of_conservedPredecessors
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (profile : ℂ)
    (Y R : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ) (col : Fin m → Fin 3)
    (σ : Equiv.Perm (Fin s.q)) (hκ : ∑ a, κ a = 0) :
    let A := selectedPlaneOccurrenceFamily s
    let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
    let U : SelectedPlaneWords := fun _ _ β col => routeB_projectedReceivingWord R β col
    let β v (δ : Fin (s.fields v) → JetMultiIndex) l := ((s.legs v l).1, δ l)
    let dirs v δ := selectedPlaneDirections ∘ β v δ
    let colour v (i : Fin (s.sources v)) := col (s.sourceSlots.symm ⟨v,i⟩)
    let leaf (B : SelectedPlaneWords) v (μ : (Fin (s.fields v) ⊕ Fin (s.sources v)) →
        ReferenceSamplingPlane) :=
      ∑ δ : Fin (s.fields v) → JetMultiIndex,
        planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D)
          (B (s.fields v) (s.sources v) (β v δ) (colour v)) (dirs v δ) μ
    (∀ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
      (∀ e, selectedPlaneBlackColour s (σ e) = selectedPlaneWhiteColour s e) →
      let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
      let p := G.routeMomenta (retainedCharge (retainedVertex s.pick s.sourceSlots) κ)
      let P := packet7C3Parameters D
      ∀ k, (∏ e, P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
        (if selectedPlaneBlackColour s (σ e) then 1 else -1)
        (P.chartInv (referenceWickAngularMomentum (p k e)))) ≠ 0 →
        ∀ v, let μ := planeLegMomentum s.pick s.sourceSlots σ (p k) κ v
          (∑ l, μ l) = 0 → leaf X v μ = (-1 : ℂ)^(s.sources v) * leaf U v μ) →
    routeBScalarProfileJetRow D g j s κ profile X col σ =
      (-1 : ℂ)^m * routeBScalarProfileJetRow D g j s κ profile U col σ := by
  classical
  intro A X U β dirs colour leaf hLeaf
  let χ := selectedPlaneBlackColour s
  let ψ := selectedPlaneWhiteColour s
  let weight := profile * (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
    selectedPlaneOccurrenceFactor s * A.wickSign)
  let V (B : SelectedPlaneWords) v δ : VM (s.fields v) (s.sources v) :=
    B (s.fields v) (s.sources v) (β v δ) (colour v)
  let (B : SelectedPlaneWords) v δ : IsFiniteMeasure (V B v δ).variation :=
    complexMeasure_isFiniteMeasure_variation _
  let read (B : SelectedPlaneWords) :=
    ∑ δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex,
      planeRoutedReadoutTerm D g j A s.pick 0 χ ψ (fun v => dirs v (δ v)) s.sourceSlots
        (fun v => V B v (δ v)) κ σ
  change weight * read X = (-1 : ℂ)^m * (weight * read U)
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · by_cases hm : ∀ e, χ (σ e) = ψ e
    · have hOuter (l : Fin (s.q + s.q)) :
          (finSumFinEquiv (m := s.q + s.q) (n := 0)).symm l = Sum.inl l :=
        finSumFinEquiv_symm_apply_castAdd (n := 0) l
      have hb (i : Fin s.q) : A.blackVertex i = (s.pick (.inl i)).1 := by
        simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
          firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]
      have hw (i : Fin s.q) : A.whiteVertex i = (s.pick (.inr (.inl i))).1 := by
        have hi : i.addNat s.q = Fin.natAdd s.q i := by
          ext
          simp only [Fin.val_addNat, Fin.val_natAdd]
          omega
        have hSplit : finSumFinEquiv.symm (i.addNat s.q) = (Sum.inr i : Fin s.q ⊕ Fin s.q) := by
          rw [hi]
          exact finSumFinEquiv_symm_apply_natAdd i
        simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
          firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
        simp only [hOuter, Sum.map_inl, hSplit, Equiv.sumAssoc_apply_inl_inr]
      have hs : ∑ v, s.sources v = m := by
        have h := Fintype.card_congr s.sourceSlots
        simpa only [Fintype.card_fin, Fintype.card_sigma] using h.symm
      let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
      let P := packet7C3Parameters D
      let p := G.routeMomenta (retainedCharge (retainedVertex s.pick s.sourceSlots) κ)
      let K := {e : Fin s.q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
      let line (k : K) e := P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
        (if χ (σ e) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (p k e)))
      let μ (k : K) v := planeLegMomentum s.pick s.sourceSlots σ (p k) κ v
      have hPoint (k : K) :
          (∏ e, line k e) * ∏ v, leaf X v (μ k v) =
            (-1 : ℂ)^m * ((∏ e, line k e) * ∏ v, leaf U v (μ k v)) := by
        by_cases hline : (∏ e, line k e) = 0
        · simp [hline]
        · have hLocal (v : Fin (s.r+1)) :
              leaf X v (μ k v) = (-1 : ℂ)^(s.sources v) * leaf U v (μ k v) :=
            hLeaf hc hm k hline v (routeB_planeLegMomentum_sum_eq_zero s.pick s.sourceSlots σ 0
              A.blackVertex A.whiteVertex hb hw hc κ hκ k v)
          calc
            _ = (∏ e, line k e) *
                ∏ v, ((-1 : ℂ)^(s.sources v) * leaf U v (μ k v)) :=
              congrArg ((∏ e, line k e) * ·) (Finset.prod_congr rfl fun v _ => hLocal v)
            _ = _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
              ring
      have hInt : (∫ k : K, (∏ e, line k e) * ∏ v, leaf X v (μ k v)
          ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane))) =
          (-1 : ℂ)^m * ∫ k : K, (∏ e, line k e) * ∏ v, leaf U v (μ k v)
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall hPoint)
      dsimp only [read]
      rw [packet9RouteB_planeScalarMatching_sumJets D g j hz A s.pick 0 χ ψ s.sourceSlots κ σ
        hc hm (V X) dirs,
        packet9RouteB_planeScalarMatching_sumJets D g j hz A s.pick 0 χ ψ s.sourceSlots κ σ
          hc hm (V U) dirs]
      change weight * (_ * (_ * (_ * (∫ k : K, (∏ e, line k e) * ∏ v, leaf X v (μ k v)
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))))) = _
      rw [hInt]
      ring
    · simp only [read, planeRoutedReadoutTerm, dite_eq_left hc, dite_eq_right hm,
        Finset.sum_const_zero, mul_zero]
  · simp only [read, planeRoutedReadoutTerm, dite_eq_right hc, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
