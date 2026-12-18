-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueSectors
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
import all TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
import TiltedIsing.Impl.Reference.PlaneLeafBound

/-! # Coupling commutation of the physical glue

The colour-diagonal glue (`RouteBColourGlueAt`) lifts to the glue of the coupled physical tables
(`RouteBPhysicalGlueAt`): the routed readout term, the receiver leaf and the exterior action are
linear in the ordered source colours. The generalization of
`routeB_scalarMatching_chiralitySum_eq_orderedLeaves`
to shapes with retained field legs is a copy of its proof; only the continuity of the retained-leg
momenta is new. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Copy of `routeB_scalarMatching_chiralitySum_eq_orderedLeaves`
for shapes with `t` retained field legs. -/
theorem routeB_scalarMatching_chiralitySum_eq_orderedLeaves_gen
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (Y : SelectedPlaneWords) (col : Fin m → Fin 3) (coupling : Fin 3 → Bool → ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin d.q))
    (weight : ℂ)
    (hc : (diracWickContractionGraph (selectedPlaneOccurrenceFamily d).blackVertex
      (selectedPlaneOccurrenceFamily d).whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, selectedPlaneBlackColour d (σ e) = selectedPlaneWhiteColour d e) :
    let A := selectedPlaneOccurrenceFamily d
    let dirs v := selectedPlaneDirections ∘ d.legs v
    let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
    let p := G.routeMomenta (retainedCharge (retainedVertex d.pick d.sourceSlots) κ)
    let μ k v := planeLegMomentum d.pick d.sourceSlots σ (p k) κ v
    let spec e := planeWickSpectrum D g j (selectedPlaneBlackColour d (σ e))
      (planeBlackDirs d.pick dirs (σ e)) (planeWhiteDirs d.pick dirs e)
    let leaf k (v : Fin (d.r + 1)) (ω : Fin (d.sources v) → Bool) :=
      (∏ i, coupling (col (d.sourceSlots.symm ⟨v,i⟩)) (ω i)) *
        planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
          (Y (d.fields v) (d.sources v) (d.legs v) (packet9MarkedChiralityColour ∘ ω)) (μ k v)
    (∑ ω : Fin m → Bool, (∏ i, coupling (col i) (ω i)) *
      (weight * planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots
        (selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω)) κ σ)) =
      weight * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (d.r + 1) // v ≠ (0 : Fin (d.r + 1))} *
          ∫ k, (∏ e, spec e (p k e)) * ∏ v, ∑ ω, leaf k v ω
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))) := by
  classical
  intro A dirs G p μ spec leaf
  let K := {e : Fin d.q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let ν : Measure K := Measure.pi fun _ => volume
  let V (ω : Fin m → Bool) := selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω)
  let L (k : K) := ∏ e, spec e (p k e)
  let B (k : K) (ω : Fin m → Bool) :=
    ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (V ω v) (μ k v)
  let c (ω : Fin m → Bool) := ∏ i, coupling (col i) (ω i)
  let a : ℂ := (((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
    Fintype.card {v : Fin (d.r + 1) // v ≠ (0 : Fin (d.r + 1))}
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hLine : Integrable L ν := integrable_routed_prod G _ spec
    (fun _ => continuous_planeWickSpectrum D g j hz _ _ _)
    (fun _ => bounded_planeWickSpectrum D g j hz _ _ _)
    (fun _ => integrable_planeWickSpectrum D g j hz _ _ _)
  have hμ (v : Fin (d.r + 1)) : Continuous (fun k : K => μ k v) := by
    apply continuous_pi
    intro l
    rcases l with l | l
    · dsimp only [μ, planeLegMomentum]
      rcases h : d.pick.symm ⟨v,l⟩ with b | (w | t)
      · simp only [Sum.elim_inl]
        exact continuous_routeMomenta G _ (σ.symm b)
      · simp only [Sum.elim_inr, Sum.elim_inl]
        exact (continuous_routeMomenta G _ w).neg
      · simp only [Sum.elim_inr]
        exact continuous_const
    · exact continuous_const
  have hInt (ω : Fin m → Bool) : Integrable (fun k => c ω * (L k * B k ω)) ν := by
    letI (v : Fin (d.r + 1)) : IsFiniteMeasure (V ω v).variation :=
      complexMeasure_isFiniteMeasure_variation _
    have hB : Continuous (fun k : K => B k ω) :=
      continuous_finsetProd _ fun v _ => (continuous_planeLeafReadout _ _ (V ω v)).comp (hμ v)
    apply Integrable.const_mul
    apply hLine.mul_bdd hB.aestronglyMeasurable (c := ∏ v, (V ω v).variation.real Set.univ)
    exact Filter.Eventually.of_forall fun k => by
      dsimp only [B]
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
        norm_planeLeafReadout_le _ _ (V ω v) (μ k v)
  have hPoint (k : K) : (∑ ω, c ω * (L k * B k ω)) = L k * ∏ v, ∑ ω, leaf k v ω := by
    let e := d.sourceSlots.arrowCongr (Equiv.refl Bool)
    have hprod (ω : Fin m → Bool) :
        c ω = ∏ v, ∏ i, coupling (col (d.sourceSlots.symm ⟨v,i⟩)) (ω (d.sourceSlots.symm ⟨v,i⟩)) := by
      let F (l : Σ v, Fin (d.sources v)) :=
        coupling (col (d.sourceSlots.symm l)) (ω (d.sourceSlots.symm l))
      calc
        c ω = ∏ l, F l := by
          simpa [c, F] using (d.sourceSlots.symm.prod_comp
            (fun i : Fin m => coupling (col i) (ω i))).symm
        _ = _ := Fintype.prod_sigma' (fun v i => F ⟨v,i⟩)
    simp only [← mul_left_comm (L k), ← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv (e.trans (Equiv.piCurry (fun v (_ : Fin (d.sources v)) => Bool)))
    intro ω
    rw [hprod, ← Finset.prod_mul_distrib]
    rfl
  change (∑ ω, c ω * (weight * planeRoutedReadoutTerm D g j A d.pick 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs d.sourceSlots (V ω) κ σ)) =
    weight * (s * (a * ∫ k, L k * ∏ v, ∑ ω, leaf k v ω ∂ν))
  have hTerm (ω : Fin m → Bool) :
      planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots (V ω) κ σ =
      s * (a * ∫ k, L k * B k ω ∂ν) := by
    unfold planeRoutedReadoutTerm
    rw [dite_eq_left hc, dite_eq_left hm]
  simp_rw [hTerm]
  calc
    _ = weight * (s * (a * ∑ ω, ∫ k, c ω * (L k * B k ω) ∂ν)) := by
      simp only [integral_const_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ac_rfl
    _ = _ := by rw [← integral_finsetSum _ (fun ω _ => hInt ω)]; simp_rw [hPoint]

/-- The routed readout term is linear in the ordered source colours. -/
theorem routeB_routedTerm_coupledWords_aux (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (Y : SelectedPlaneWords) (col : Fin m → Fin 3) (coupling : Fin 3 → Bool → ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin d.q)) :
    (∑ ω : Fin m → Bool, (∏ i, coupling (col i) (ω i)) *
      planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun v => selectedPlaneDirections ∘ d.legs v) d.sourceSlots
        (selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω)) κ σ) =
    planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun v => selectedPlaneDirections ∘ d.legs v) d.sourceSlots
      (selectedPlaneVertexInput d (routeBScalarCoupledWords Y coupling) col) κ σ := by
  classical
  by_cases hc : (diracWickContractionGraph (selectedPlaneOccurrenceFamily d).blackVertex
      (selectedPlaneOccurrenceFamily d).whiteVertex σ).reachableSetoid = ⊤
  · by_cases hm : ∀ e, selectedPlaneBlackColour d (σ e) = selectedPlaneWhiteColour d e
    · have h := routeB_scalarMatching_chiralitySum_eq_orderedLeaves_gen D g j hz d Y col coupling κ σ 1
        hc hm
      simp only [one_mul] at h
      rw [h]
      unfold planeRoutedReadoutTerm
      rw [dite_eq_left hc, dite_eq_left hm]
      simp only [selectedPlaneVertexInput, coupled_leaf]
    · simp only [planeRoutedReadoutTerm, dite_eq_left hc, dite_eq_right hm, mul_zero,
        Finset.sum_const_zero]
  · simp only [planeRoutedReadoutTerm, dite_eq_right hc, mul_zero, Finset.sum_const_zero]

/-- The routed readout term with the direction convention of `routeBGroupedWickTerm`. -/
theorem routeB_routedTerm_coupledWords (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (d : SelectedPlaneShape (m := m) out)
    (Y : SelectedPlaneWords) (col : Fin m → Fin 3) (coupling : Fin 3 → Bool → ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin d.q)) :
    (∑ ω : Fin m → Bool, (∏ i, coupling (col i) (ω i)) *
      planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
        (selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω)) κ σ) =
    planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
      (selectedPlaneVertexInput d (routeBScalarCoupledWords Y coupling) col) κ σ :=
  routeB_routedTerm_coupledWords_aux D g j hz d Y col coupling κ σ

theorem receiverLeaf_sum_smul {ι : Type*} (D : AdaptedInfraredCutoffData) {f m : ℕ}
    (s : Finset ι) (c : ι → ℂ) (V : ι → VM f m) (d : Fin f → List (Fin 2))
    (p : Slots f m → Plane) :
    receiverLeaf D (∑ i ∈ s, c i • V i) d p = ∑ i ∈ s, c i * receiverLeaf D (V i) d p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [receiverLeaf_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, receiverLeaf_add', receiverLeaf_smul', ih]

/-- The receiver leaf of coupled words. -/
theorem receiverLeaf_coupledWords (D : AdaptedInfraredCutoffData) (Y : SelectedPlaneWords)
    (coupling : Fin 3 → Bool → ℂ) {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3)
    (p : Slots f n → Plane) :
    receiverLeaf D (routeBScalarCoupledWords Y coupling f n β col) (selectedPlaneDirections ∘ β) p =
      ∑ ω : Fin n → Bool, (∏ i, coupling (col i) (ω i)) *
        receiverLeaf D (Y f n β (packet9MarkedChiralityColour ∘ ω)) (selectedPlaneDirections ∘ β) p :=
  receiverLeaf_sum_smul D Finset.univ _ _ _ _

theorem routeB_aux_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (a b w : ℂ) (c : ι → ℂ)
    (T : ι → κ → ℂ) :
    a * (b * (w * ∑ k, ∑ i, c i * T i k)) = ∑ i, c i * (a * (b * (w * ∑ k, T i k))) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- The grouped Wick term is linear in the ordered source colours. -/
theorem routeBGroupedWickTerm_coupled (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (Y : SelectedPlaneWords) (coupling : Fin 3 → Bool → ℂ)
    {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3) (p : Slots f n → Plane)
    (d : SelectedPlaneShape (m := n) β) :
    routeBGroupedWickTerm D g j (routeBScalarCoupledWords Y coupling) β col p d =
      ∑ ω : Fin n → Bool, (∏ i, coupling (col i) (ω i)) *
        routeBGroupedWickTerm D g j Y β (packet9MarkedChiralityColour ∘ ω) p d := by
  classical
  unfold routeBGroupedWickTerm
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Equiv.Perm (Fin d.q)))) rfl
    (fun σ _ => (routeB_routedTerm_coupledWords D g j hz d Y col coupling p σ).symm)
  rw [h]
  exact routeB_aux_sum_comm _ _ _ _ _

theorem routeB_aux_sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℂ) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The exterior action of coupled words. -/
theorem receiverAction_coupledWords (D : AdaptedInfraredCutoffData) (Y : SelectedPlaneWords)
    (coupling : Fin 3 → Bool → ℂ) {f n : ℕ} (co : Fin n → Fin 3) (α : Fin f → Bool × Bool)
    (μ : Slots f n → Plane) :
    receiverAction D (routeBScalarCoupledWords Y coupling) co α μ =
      ∑ ω : Fin n → Bool, (∏ i, coupling (co i) (ω i)) *
        receiverAction D Y (packet9MarkedChiralityColour ∘ ω) α μ := by
  classical
  unfold receiverAction receiverAlt
  simp only [receiverLeaf_coupledWords, Finset.mul_sum]
  refine (routeB_aux_sum_comm3 _).trans ?_
  exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun π _ =>
    Finset.sum_congr rfl fun β _ => by ring

/-- The grouped leaf table of coupled words. -/
theorem routeBGroupedLeafTable_coupled (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (coupling : Fin 3 → Bool → ℂ)
    {Y VY : SelectedPlaneWords} (h : RouteBGroupedLeafTable D g j M Y VY) :
    RouteBGroupedLeafTable D g j M (routeBScalarCoupledWords Y coupling)
      (routeBScalarCoupledWords VY coupling) := by
  classical
  intro f n hf he hn β col p hp
  simp only [routeBGroupedWickTerm_coupled D g j hz Y coupling β col p, receiverLeaf_coupledWords]
  exact hasSum_sum fun ω _ => (h hf he hn β _ p hp).mul_left _

/-- The preparation commutes with coupling at the level of exterior actions. -/
theorem receiverAction_prepared_coupledWords (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    (V : SelectedPlaneWords) (coupling : Fin 3 → Bool → ℂ) {f n : ℕ} (co : Fin n → Fin 3)
    (α : Fin f → Bool × Bool) (μ : Slots f n → Plane) :
    receiverAction D (prepared D g J (routeBScalarCoupledWords V coupling)) co α μ =
      ∑ ω : Fin n → Bool, (∏ i, coupling (co i) (ω i)) *
        receiverAction D (prepared D g J V) (packet9MarkedChiralityColour ∘ ω) α μ := by
  classical
  rw [receiverAction_prepared, receiverAction_coupledWords]
  simp only [receiverAction_prepared, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  · by_cases h : f = 2 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [Fintype.sum_unique]
      simp only [Fin.prod_univ_zero, one_mul]
      exact congrArg (fun c => receiverAction D (selectedP180KineticSubtraction D g J) c α μ)
        (Subsingleton.elim _ _)
    · simp only [receiverAction_kinetic_eq_zero D g J h, mul_zero, Finset.sum_const_zero]

/-- The coupling lift of the colour-diagonal glue. -/
theorem routeBPhysicalGlueAt_of_colourGlue (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (j M : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {Y Y' : SelectedPlaneWords} (h : RouteBColourGlueAt D g j M Y Y') :
    RouteBPhysicalGlueAt D g c j M Y Y' := by
  classical
  obtain ⟨VY, hT, hA⟩ := h
  refine ⟨routeBScalarCoupledWords VY (packet9ChiralityTransport D c),
    routeBGroupedLeafTable_coupled D g j M hz _ hT, ?_⟩
  intro f n he hf hn co α μ hμ hband
  rw [receiverAction_coupledWords, receiverAction_prepared_coupledWords]
  exact Finset.sum_congr rfl fun ω _ => by rw [hA he hf hn _ α μ hμ hband]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
