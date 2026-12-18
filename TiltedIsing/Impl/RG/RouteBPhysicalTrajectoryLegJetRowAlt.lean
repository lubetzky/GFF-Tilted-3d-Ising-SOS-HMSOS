-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegShapeLoop
import TiltedIsing.Impl.Reference.PlaneLeafBound
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Jet-summed rows with retained legs: linearity and local field permutations

The raw row of a shape with `t` retained legs takes a family of vertex measures indexed by the
jets of the field legs of the vertex. It is linear in the vertex measures
(`routeB_legJetRowRaw_sum_fieldPermutations`, the analogue for `t` retained legs of
`routed_sum_fieldPermutations`) and transforms under local field permutations with the product of
the local signs (`routeB_legJetRowRaw_permuteFields`). -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Linearity of the routed readout of one matching in the vertex measures, expanded over
independent local field permutations (copied from `routed_sum_fieldPermutations`, which is private
and has no retained legs). -/
theorem routeB_legReadout_sum_fieldPermutations
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (ds : ∀ v, Fin (s.fields v) → List (Fin 2))
    (U : ∀ v, Equiv.Perm (Fin (s.fields v)) → VM (s.fields v) (s.sources v))
    [∀ v π, IsFiniteMeasure (U v π).variation]
    (c : ∀ v, Equiv.Perm (Fin (s.fields v)) → ℂ) :
    let A := selectedPlaneOccurrenceFamily s
    let read (V : ∀ v, VM (s.fields v) (s.sources v)) :=
      planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s)
        (selectedPlaneWhiteColour s) ds
        s.sourceSlots V κ σ
    read (fun v => ∑ π, c v π • U v π) =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) * read (fun v => U v (π v)) := by
  classical
  intro A read
  let pick := s.pick
  let χ := selectedPlaneBlackColour s
  let ψ := selectedPlaneWhiteColour s
  let dirs := ds
  let P := packet7C3Parameters D
  let slot := s.sourceSlots
  change planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs slot
      (fun v => ∑ π, c v π • U v π) κ σ = _
  have hRead :
      read (fun v => ∑ π, c v π • U v π) =
        ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) * read (fun v => U v (π v)) := by
    unfold read planeRoutedReadoutTerm
    split
    next hc =>
      split
      next hm =>
        let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
        let charge := retainedCharge (retainedVertex pick slot) κ
        let K := {e : Fin s.q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
        let ν : Measure K := Measure.pi fun _ => volume
        let p (k : K) := G.routeMomenta charge k
        let μ k v := planeLegMomentum pick slot σ (p k) κ v
        let spec e := planeWickSpectrum D g j (χ (σ e))
          (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)
        let weight (k : K) := ∏ e, spec e (p k e)
        let leaf v π k := planeLeafReadout P (planeHalf_pos D) (U v π) (μ k v)
        let C : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (s.r+1) // v ≠ 0})
        let term (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (k : K) :=
          weight k * ∏ v, leaf v (π v) k
        have hMom (v : Fin (s.r+1)) : Continuous (fun k : K => μ k v) := by
          apply continuous_pi
          intro l
          rcases l with l | l
          · dsimp only [μ, planeLegMomentum]
            rcases hp : pick.symm ⟨v,l⟩ with b | (w | t)
            · simp only [Sum.elim_inl]
              exact continuous_routeMomenta G _ (σ.symm b)
            · simp only [Sum.elim_inr, Sum.elim_inl]
              exact (continuous_routeMomenta G _ w).neg
            · simp only [Sum.elim_inr, Sum.elim_inl]
              exact continuous_const
          · exact continuous_const
        have hWeight : Integrable weight ν := integrable_routed_prod G charge spec
          (fun _ => continuous_planeWickSpectrum D g j hz _ _ _)
          (fun _ => bounded_planeWickSpectrum D g j hz _ _ _)
          (fun _ => integrable_planeWickSpectrum D g j hz _ _ _)
        have hTerm (π : ∀ v, Equiv.Perm (Fin (s.fields v))) : Integrable (term π) ν := by
          have hLeaf : Continuous (fun k : K => ∏ v, leaf v (π v) k) :=
            continuous_finsetProd _ fun v _ =>
              (continuous_planeLeafReadout P _ (U v (π v))).comp (hMom v)
          apply hWeight.mul_bdd hLeaf.aestronglyMeasurable
            (c := ∏ v, (U v (π v)).variation.real Set.univ)
          exact Filter.Eventually.of_forall fun k => by
            rw [norm_prod]
            exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
              norm_planeLeafReadout_le P _ (U v (π v)) (μ k v)
        have hLeafSum (k : K) (v : Fin (s.r+1)) :
            planeLeafReadout P (planeHalf_pos D) (∑ π, c v π • U v π) (μ k v) =
              ∑ π, c v π * leaf v π k := by
          let f := planeLeafPhase P (planeHalf_pos D) (μ k v)
          have hF := measurable_planeLeafPhase P (planeHalf_pos D) (μ k v)
          have hBound : ∀ x, ‖f x‖ ≤ 1 := fun x => (norm_planeLeafPhase P _ (μ k v) x).le
          unfold planeLeafReadout
          rw [VectorMeasure.integral_finsetSum_vectorMeasure]
          · exact Finset.sum_congr rfl fun π _ =>
              integral_complex_smul_vectorMeasure (U v π) (c v π) f hF hBound
          · intro π _
            let : IsFiniteMeasure ((c v π • U v π).variation) := by
              rw [VectorMeasure.variation_smul]
              infer_instance
            exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
              (Filter.Eventually.of_forall hBound)
        simp only [← mul_assoc (↑↑(Equiv.Perm.sign σ) : ℂ)
            ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
              Fintype.card {v : Fin (s.r+1) // v ≠ 0})]
        change (C * ∫ k, weight k *
          ∏ v, planeLeafReadout P (planeHalf_pos D) (∑ π, c v π • U v π) (μ k v) ∂ν) =
          ∑ π, (∏ v, c v (π v)) * (C * ∫ k, term π k ∂ν)
        calc
          _ = C * ∫ k, ∑ π, (∏ v, c v (π v)) * term π k ∂ν := by
            congr 1
            apply integral_congr_ae
            filter_upwards with k
            simp_rw [hLeafSum k]
            rw [Fintype.prod_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun π _ => by
              rw [Finset.prod_mul_distrib]
              unfold term
              ring
          _ = _ := by
            rw [integral_finsetSum _ (fun π _ => (hTerm π).const_mul _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [integral_const_mul]
            ring
      next _ => simp
    next _ => simp
  exact hRead

/-- The raw jet-summed row: the shape `s`, the retained momenta `κ` and a family of vertex measures
indexed by the jets of the field legs of each vertex. -/
@[expose] noncomputable def routeBLegJetRowRaw
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane)
    (Wd : ∀ v, (Fin (s.fields v) → JetMultiIndex) → VM (s.fields v) (s.sources v))
    (σ : Equiv.Perm (Fin s.q)) : ℂ :=
  let A := selectedPlaneOccurrenceFamily s
  let β v (δ : Fin (s.fields v) → JetMultiIndex) l := ((s.legs v l).1, δ l)
  (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
    selectedPlaneOccurrenceFactor s * A.wickSign) *
    ∑ δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex,
      (∏ l : Fin ℓ, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl l))
        (selectedPlaneDirections (β (s.pick (.inr (.inr l))).1 (δ (s.pick (.inr (.inr l))).1)
          (s.pick (.inr (.inr l))).2))) *
      planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s)
        (selectedPlaneWhiteColour s) (fun v => selectedPlaneDirections ∘ β v (δ v))
        s.sourceSlots (fun v => Wd v (δ v)) κ σ

/-- The profile row is the raw row of the vertex measures of the table. -/
theorem routeBFieldProfileJetRow_eq_raw
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (σ : Equiv.Perm (Fin s.q)) :
    routeBFieldProfileJetRow D g j s κ U col σ =
      routeBLegJetRowRaw D g j s κ (fun v δ =>
        U (s.fields v) (s.sources v) (fun l => ((s.legs v l).1, δ l))
          (fun i => col (s.sourceSlots.symm ⟨v,i⟩))) σ := rfl

/-- Linearity of the raw row in the vertex measures. -/
theorem routeB_legJetRowRaw_sum_fieldPermutations
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin s.q))
    (U : ∀ v, Equiv.Perm (Fin (s.fields v)) → (Fin (s.fields v) → JetMultiIndex) →
      VM (s.fields v) (s.sources v))
    (c : ∀ v, Equiv.Perm (Fin (s.fields v)) → ℂ) :
    routeBLegJetRowRaw D g j s κ (fun v δ => ∑ π, c v π • U v π δ) σ =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) *
        routeBLegJetRowRaw D g j s κ (fun v δ => U v (π v) δ) σ := by
  classical
  unfold routeBLegJetRowRaw
  have h (δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) :
      planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
        (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
        (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ v l)) s.sourceSlots
        (fun v => ∑ π, c v π • U v π (δ v)) κ σ =
      ∑ π : ∀ v, Equiv.Perm (Fin (s.fields v)), (∏ v, c v (π v)) *
        planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
          (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
          (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ v l)) s.sourceSlots
          (fun v => U v (π v) (δ v)) κ σ := by
    letI (v) (π) : IsFiniteMeasure (U v π (δ v)).variation :=
      complexMeasure_isFiniteMeasure_variation _
    exact routeB_legReadout_sum_fieldPermutations D g j hz s κ σ
      (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ v l)) (fun v π => U v π (δ v)) c
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

private theorem legRow_aux (a p w r r' : ℂ) (h : r = r') :
    a * (p * (w * r)) = p * (w * (a * r')) := by
  subst h
  ring

private theorem legRow_final {ι κ : Type*} [Fintype ι] [Fintype κ] (a bw aw P : ℂ)
    (X : ι → ℂ) (Y : κ → ℂ) (h : ∑ i, bw * X i = P * ∑ k, aw * Y k) :
    (a * bw) * ∑ i, X i = P * ((a * aw) * ∑ k, Y k) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  calc _ = a * (bw * ∑ i, X i) := by ring
    _ = a * (P * (aw * ∑ k, Y k)) := by rw [h]
    _ = _ := by ring

/-- Local field permutations of the shape change the raw row only by the product of the local
signs; the jets and the vertex measures are transported along the permutations. -/
theorem routeB_legJetRowRaw_permuteFields
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q))
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (Wd : ∀ v, (Fin (s.fields v) → JetMultiIndex) → VM (s.fields v) (s.sources v)) :
    routeBLegJetRowRaw D g j (s.permuteLegFields π) κ Wd (routeBLegMatchingPermEquiv s π σ) =
      (∏ v, ((π v).sign : ℂ)) * routeBLegJetRowRaw D g j s κ
        (fun v δ => (Wd v (fun l => δ ((π v).symm l))).map (fun x => x ∘ Sum.map (π v) id)) σ := by
  classical
  unfold routeBLegJetRowRaw
  let E : ((v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) ≃
      ((v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) :=
    Equiv.piCongrRight fun v => Equiv.arrowCongr (π v).symm (Equiv.refl _)
  have hE (δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) (v : Fin (s.r+1))
      (l : Fin (s.fields v)) : E δ v ((π v).symm l) = δ v l := by
    simp [E, Equiv.arrowCongr]
  let derivU (δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) : ℂ :=
    ∏ l : Fin ℓ, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl l))
      (selectedPlaneDirections (((s.permuteLegFields π).legs ((s.permuteLegFields π).pick (.inr (.inr l))).1 ((s.permuteLegFields π).pick (.inr (.inr l))).2).1,
        δ ((s.permuteLegFields π).pick (.inr (.inr l))).1 ((s.permuteLegFields π).pick (.inr (.inr l))).2))
  let derivS (δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) : ℂ :=
    ∏ l : Fin ℓ, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl l))
      (selectedPlaneDirections ((s.legs (s.pick (.inr (.inr l))).1 (s.pick (.inr (.inr l))).2).1,
        δ (s.pick (.inr (.inr l))).1 (s.pick (.inr (.inr l))).2))
  have hder (δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) :
      derivU δ = derivS (E δ) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    have hx : ((s.permuteLegFields π)).pick (.inr (.inr l)) = Equiv.sigmaCongrRight π (s.pick (.inr (.inr l))) := rfl
    rw [hx]
    rcases s.pick (.inr (.inr l)) with ⟨v, l'⟩
    simp only [Equiv.sigmaCongrRight_apply]
    change planeDerivFactor _ _ _ (selectedPlaneDirections ((s.legs v ((π v).symm (π v l'))).1,
      δ v (π v l'))) = planeDerivFactor _ _ _ (selectedPlaneDirections ((s.legs v l').1,
      E δ v l'))
    rw [(π v).symm_apply_apply]
    congr 4
  have hTerm (δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex) :
      (selectedPlaneOccurrenceFamily (s.permuteLegFields π)).wickSign *
        (derivU δ * planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily (s.permuteLegFields π)) ((s.permuteLegFields π)).pick 0
          (selectedPlaneBlackColour (s.permuteLegFields π)) (selectedPlaneWhiteColour (s.permuteLegFields π))
          (fun v => selectedPlaneDirections ∘ fun l => (((s.permuteLegFields π).legs v l).1, δ v l))
          ((s.permuteLegFields π)).sourceSlots (fun v => Wd v (δ v)) κ (routeBLegMatchingPermEquiv s π σ)) =
      (∏ v, ((π v).sign : ℂ)) * ((selectedPlaneOccurrenceFamily s).wickSign *
        (derivS (E δ) * planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
          (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
          (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, E δ v l))
          s.sourceSlots (fun v => (Wd v (fun l => E δ v ((π v).symm l))).map
            (fun x => x ∘ Sum.map (π v) id)) κ σ)) := by
    have hread := routeB_legReadout_permuteFields D g j s π σ κ hκ
      (fun v l => selectedPlaneDirections ((s.legs v l).1, E δ v l)) (fun v => Wd v (δ v))
    have hWd : (fun v => (Wd v (fun l => E δ v ((π v).symm l))).map
        (fun x => x ∘ Sum.map (π v) id)) =
        fun v => (Wd v (δ v)).map (fun x => x ∘ Sum.map (π v) id) := by
      funext v
      have : (fun l => E δ v ((π v).symm l)) = δ v := funext (hE δ v)
      rw [this]
    have hDir : (fun v => selectedPlaneDirections ∘ fun l => (((s.permuteLegFields π).legs v l).1, δ v l)) =
        fun v l => selectedPlaneDirections ((s.legs v ((π v).symm l)).1, E δ v ((π v).symm l)) := by
      funext v l
      change selectedPlaneDirections ((s.legs v ((π v).symm l)).1, δ v l) = _
      rw [hE δ v l]
    rw [hWd, hDir, hder δ]
    dsimp only at hread
    refine (mul_left_comm _ _ _).trans ?_
    refine (congrArg (derivS (E δ) * ·) hread).trans ?_
    exact legRow_aux _ _ _ _ _ rfl
  have hSum : ∑ δ, (selectedPlaneOccurrenceFamily (s.permuteLegFields π)).wickSign *
      (derivU δ * planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily (s.permuteLegFields π)) ((s.permuteLegFields π)).pick 0
          (selectedPlaneBlackColour (s.permuteLegFields π)) (selectedPlaneWhiteColour (s.permuteLegFields π))
          (fun v => selectedPlaneDirections ∘ fun l => (((s.permuteLegFields π).legs v l).1, δ v l))
          ((s.permuteLegFields π)).sourceSlots (fun v => Wd v (δ v)) κ (routeBLegMatchingPermEquiv s π σ)) =
      (∏ v, ((π v).sign : ℂ)) * ∑ δ', (selectedPlaneOccurrenceFamily s).wickSign *
        (derivS δ' * planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
          (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
          (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ' v l))
          s.sourceSlots (fun v => (Wd v (fun l => δ' v ((π v).symm l))).map
            (fun x => x ∘ Sum.map (π v) id)) κ σ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun δ _ => hTerm δ).trans ?_
    exact E.sum_comp (fun δ' => (∏ v, ((π v).sign : ℂ)) * ((selectedPlaneOccurrenceFamily s).wickSign *
        (derivS δ' * planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
          (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
          (fun v => selectedPlaneDirections ∘ fun l => ((s.legs v l).1, δ' v l))
          s.sourceSlots (fun v => (Wd v (fun l => δ' v ((π v).symm l))).map
            (fun x => x ∘ Sum.map (π v) id)) κ σ)))
  exact legRow_final _ _ _ _ _ _ hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
