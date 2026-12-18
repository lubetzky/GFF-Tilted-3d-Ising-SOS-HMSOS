-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegShapeTransport
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
import TiltedIsing.Impl.RG.RouteBSelectedLoopRelabel

/-! # Signed transport of a routed readout under local field permutations (retained legs)

The analogue for a shape with `t` retained legs of `routeB_scalarProfileMatching_permuteFields`, at
the level of the signed readout of one matching with arbitrary field directions. The routed
integral keeps the same shell, the same ordered source momenta and the same retained momenta. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem legLeafReadout_map_slots (D : AdaptedInfraredCutoffData)
    {f m : ℕ} (U : VM f m) (e : Equiv.Perm (Slots f m))
    (p : Slots f m → ReferenceSamplingPlane) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (planeHalf_pos D) (U.map (fun x => x ∘ e)) p =
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (planeHalf_pos D) U (p ∘ e.symm) := by
  letI := complexMeasure_isFiniteMeasure_variation U
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
    (packet7C3Parameters D) (planeHalf_pos D) p
  let M (x : Pos f m) := x ∘ e
  have hM : Measurable M := measurable_pi_iff.mpr fun l => measurable_pi_apply (e l)
  have hF : Measurable F := measurable_planeLeafPhase _ _ _
  have hInt : U.Integrable (F ∘ M) :=
    Integrable.of_bound (hF.comp hM).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x =>
        (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
          (packet7C3Parameters D) (planeHalf_pos D) p (M x)).le)
  unfold planeLeafReadout
  rw [VectorMeasure.integral_map hM hF.aestronglyMeasurable hInt]
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  unfold planeLeafPhase
  let L := planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
  change (∏ l, Complex.exp (L (p l) (x (e l)))) =
    ∏ l, Complex.exp (L (p (e.symm l)) (x l))
  exact (Finset.prod_congr rfl fun l _ => congrArg (fun q => Complex.exp (L (p q) (x (e l))))
    (e.symm_apply_apply l).symm).trans
      (Equiv.prod_comp e (fun l => Complex.exp (L (p (e.symm l)) (x l))))

private theorem legLoop_pi_fintype_irrel
    {ι : Type*} (A B : Fintype ι) :
    @Measure.pi ι (fun _ => ReferenceSamplingPlane) A
      (fun _ => inferInstance) (fun _ => volume) =
    @Measure.pi ι (fun _ => ReferenceSamplingPlane) B
      (fun _ => inferInstance) (fun _ => volume) := by
  rw [Subsingleton.elim A B]

open Classical in
private noncomputable def legLoopVolume {V : Type*} {q : ℕ}
    (G : DiracConnectedIncidence V q) :
    Measure ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :=
  Measure.pi fun _ => volume

open Classical in
private theorem legLoop_integral_transport
    {V : Type*} [Fintype V] {q : ℕ} (G H : DiracConnectedIncidence V q)
    (e : Equiv.Perm (Fin q)) (hs : ∀ i, H.source (e i) = G.source i)
    (ht : ∀ i, H.target (e i) = G.target i) (a : V → ReferenceSamplingPlane)
    (ha : ∑ v, a v = 0) (F E : (Fin q → ReferenceSamplingPlane) → ℂ)
    (h : ∀ p, F (p ∘ e.symm) = E p) :
    (∫ k, F (H.routeMomenta a k) ∂(legLoopVolume H)) =
      ∫ k, E (G.routeMomenta a k) ∂(legLoopVolume G) := by
  have hRoute := G.integral_routeMomenta_relabel H e hs ht a ha F
  simp only [MeasureTheory.volume_pi] at hRoute
  calc
    _ = _ := (Eq.trans ?_ hRoute)
    _ = _ := ?_
  · unfold legLoopVolume
    rw [legLoop_pi_fintype_irrel]
  · have hFunction : (fun k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane =>
        F (fun i => G.routeMomenta a k (e.symm i))) = fun k => E (G.routeMomenta a k) :=
      funext fun k => h (G.routeMomenta a k)
    rw [hFunction]
    unfold legLoopVolume
    rw [legLoop_pi_fintype_irrel]

open Classical in
private theorem legLoop_readout_connected
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {ℓ r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+ℓ))
    (pick : Fin q ⊕ (Fin q ⊕ Fin ℓ) ≃ Σ v, Fin (f v))
    (χ ψ : Fin q → Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (source : Fin m → Σ v, Fin (src v)) (U : ∀ v, VM (f v) (src v))
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ i, χ (σ i) = ψ i) :
    let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
    let a := retainedCharge (retainedVertex pick source) κ
    planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs source U κ σ =
      (σ.sign : ℂ) * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
        Fintype.card {v : Fin (r+1) // v ≠ 0}) *
        ∫ k, (∏ i, planeWickSpectrum D g j (χ (σ i))
          (planeBlackDirs pick dirs (σ i)) (planeWhiteDirs pick dirs i)
          (G.routeMomenta a k i)) *
          ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
            (planeLegMomentum pick source σ (G.routeMomenta a k) κ v)
          ∂(legLoopVolume G)) := by
  intro G a
  rw [planeRoutedReadoutTerm, dite_eq_left hc, dite_eq_left hm]
  unfold legLoopVolume
  first | rfl | rw [legLoop_pi_fintype_irrel]

private theorem legLoop_readout_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {ℓ r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+ℓ))
    (pick : Fin q ⊕ (Fin q ⊕ Fin ℓ) ≃ Σ v, Fin (f v))
    (χ ψ : Fin q → Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (source : Fin m → Σ v, Fin (src v)) (U : ∀ v, VM (f v) (src v))
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (h : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid ≠ ⊤ ∨
      ¬∀ i, χ (σ i) = ψ i) :
    planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs source U κ σ = 0 := by
  classical
  rcases h with hc | hm
  · rw [planeRoutedReadoutTerm, dite_eq_right hc]
  · by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · rw [planeRoutedReadoutTerm, dite_eq_left hc, dite_eq_right hm]
    · rw [planeRoutedReadoutTerm, dite_eq_right hc]

/-- The local field sign accounts for changing the order of a matching. The routed integral uses
the same shell, unchanged ordered source momenta and unchanged retained momenta. -/
theorem routeB_legReadout_permuteFields
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {ℓ m : ℕ} {out : Fin ℓ → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out)
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q))
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (ds : ∀ v, Fin (s.fields v) → List (Fin 2))
    (V : ∀ v, VM (s.fields v) (s.sources v)) :
    let u := s.permuteLegFields π
    let τ := routeBLegMatchingPermEquiv s π σ
    let W v := (V v).map (fun x => x ∘ Sum.map (π v) id)
    (selectedPlaneOccurrenceFamily u).wickSign *
      planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily u) u.pick 0
        (selectedPlaneBlackColour u) (selectedPlaneWhiteColour u)
        (fun v l => ds v ((π v).symm l)) u.sourceSlots V κ τ =
      (∏ v, ((π v).sign : ℂ)) * ((selectedPlaneOccurrenceFamily s).wickSign *
        planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
          (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s) ds s.sourceSlots W κ σ) := by
  classical
  intro t τ W
  let e := (s.legFieldCutSorts π).2.symm
  let A := selectedPlaneOccurrenceFamily s
  let B := selectedPlaneOccurrenceFamily t
  let dt : ∀ v, Fin (t.fields v) → List (Fin 2) := fun v l => ds v ((π v).symm l)
  let xs := selectedPlaneBlackColour s
  let ys := selectedPlaneWhiteColour s
  let xt := selectedPlaneBlackColour t
  let yt := selectedPlaneWhiteColour t
  have hG := routeB_legAllocation_permutedGraph s π σ
  change diracWickContractionGraph B.blackVertex B.whiteVertex τ =
    diracWickContractionGraph A.blackVertex A.whiteVertex σ at hG
  have hLine (i : Fin s.q) :
      B.blackVertex (τ (e i)) = A.blackVertex (σ i) ∧ B.whiteVertex (e i) = A.whiteVertex i ∧
        xt (τ (e i)) = xs (σ i) ∧ yt (e i) = ys i :=
    routeB_legAllocation_permutedLine s π σ i
  have hColour : (∀ i, xs (σ i) = ys i) ↔ ∀ i, xt (τ i) = yt i := by
    constructor
    · intro h i
      obtain ⟨l, rfl⟩ := e.surjective i
      rw [(hLine l).2.2.1, (hLine l).2.2.2]
      exact h l
    · intro h i
      exact (hLine i).2.2.1.symm.trans ((h (e i)).trans (hLine i).2.2.2)
  have hDirs (i : Fin s.q) :
      planeBlackDirs t.pick dt (τ (e i)) = planeBlackDirs s.pick ds (σ i) ∧
        planeWhiteDirs t.pick dt (e i) = planeWhiteDirs s.pick ds i := by
    obtain ⟨hw, hb⟩ := routeB_legMatchingPermEquiv_slots s π σ i
    have hDir (x : Σ v, Fin (s.fields v)) :
        dt ((Equiv.sigmaCongrRight π) x).1 ((Equiv.sigmaCongrRight π) x).2 = ds x.1 x.2 := by
      obtain ⟨v,l⟩ := x
      exact congrArg (fun a => ds v a) ((π v).symm_apply_apply l)
    constructor
    · exact (congrArg (fun x : Σ v, Fin (s.fields v) => dt x.1 x.2) hb).trans (hDir _)
    · exact (congrArg (fun x : Σ v, Fin (s.fields v) => dt x.1 x.2) hw).trans (hDir _)
  have hCharge : retainedCharge (retainedVertex t.pick t.sourceSlots) κ =
      retainedCharge (retainedVertex s.pick s.sourceSlots) κ := by
    have h : retainedVertex t.pick t.sourceSlots = retainedVertex s.pick s.sourceSlots := by
      funext k
      rcases k with k | k <;> rfl
    exact congrArg (fun v => retainedCharge v κ) h
  change B.wickSign * planeRoutedReadoutTerm D g j B t.pick 0 xt yt dt t.sourceSlots V κ τ =
    (∏ v, ((π v).sign : ℂ)) * (A.wickSign *
      planeRoutedReadoutTerm D g j A s.pick 0 xs ys ds s.sourceSlots W κ σ)
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · have hc' := hG.symm ▸ hc
    by_cases hm : ∀ i, xs (σ i) = ys i
    · have hm' := hColour.mp hm
      let G : DiracConnectedIncidence (Fin (s.r+1)) s.q :=
        diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
      let H : DiracConnectedIncidence (Fin (s.r+1)) s.q :=
        diracWickConnectedIncidence 0 B.blackVertex B.whiteVertex τ hc'
      let a := retainedCharge (retainedVertex s.pick s.sourceSlots) κ
      have ha : ∑ v, a v = 0 := (retainedCharge_sum _ _).trans hκ
      let F (p : Fin s.q → ReferenceSamplingPlane) :=
        (∏ i, planeWickSpectrum D g j (xt (τ i)) (planeBlackDirs t.pick dt (τ i))
          (planeWhiteDirs t.pick dt i) (p i)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (V v)
          (planeLegMomentum t.pick t.sourceSlots τ p κ v)
      let E (p : Fin s.q → ReferenceSamplingPlane) :=
        (∏ i, planeWickSpectrum D g j (xs (σ i)) (planeBlackDirs s.pick ds (σ i))
          (planeWhiteDirs s.pick ds i) (p i)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (W v)
          (planeLegMomentum s.pick s.sourceSlots σ p κ v)
      have hIntegrand (p : Fin s.q → ReferenceSamplingPlane) : F (p ∘ e.symm) = E p := by
        apply congrArg₂ (· * ·)
        · symm
          apply Fintype.prod_equiv e
          intro i
          rw [(hLine i).2.2.1, (hDirs i).1, (hDirs i).2]
          exact congrArg (planeWickSpectrum D g j _ _ _) (congrArg p (e.symm_apply_apply i)).symm
        · refine Finset.prod_congr rfl fun v _ => ?_
          let b := (π v).sumCongr (Equiv.refl (Fin (s.sources v)))
          have hμ := routeB_legAllocation_permutedMomentum s π σ p κ v
          change planeLegMomentum t.pick t.sourceSlots τ (p ∘ e.symm) κ v ∘ b =
            planeLegMomentum s.pick s.sourceSlots σ p κ v at hμ
          have hμ' : planeLegMomentum t.pick t.sourceSlots τ (p ∘ e.symm) κ v =
              planeLegMomentum s.pick s.sourceSlots σ p κ v ∘ b.symm := by
            funext l
            exact (congrArg (planeLegMomentum t.pick t.sourceSlots τ (p ∘ e.symm) κ v)
              (b.apply_symm_apply l).symm).trans (congrFun hμ (b.symm l))
          exact (congrArg (planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (V v)) hμ').trans
            (legLeafReadout_map_slots D (V v) b _).symm
      let leftIntegral : ℂ :=
        ∫ k, F (H.routeMomenta a k) ∂(legLoopVolume H)
      let rightIntegral : ℂ :=
        ∫ k, E (G.routeMomenta a k) ∂(legLoopVolume G)
      have hSource (i : Fin s.q) : H.source (e i) = G.source i := (hLine i).1
      have hTarget (i : Fin s.q) : H.target (e i) = G.target i := (hLine i).2.1
      have hInt : leftIntegral = rightIntegral :=
        legLoop_integral_transport G H e hSource hTarget a ha F E hIntegrand
      let C := ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
        Fintype.card {v : Fin (s.r+1) // v ≠ 0})
      have hReadT : planeRoutedReadoutTerm D g j B t.pick 0 xt yt dt t.sourceSlots V κ τ =
          (τ.sign : ℂ) * (C * leftIntegral) := by
        have h := legLoop_readout_connected D g j B t.pick xt yt dt t.sourceSlots V κ τ hc' hm'
        rw [hCharge] at h
        exact h
      have hReadS : planeRoutedReadoutTerm D g j A s.pick 0 xs ys ds s.sourceSlots W κ σ =
          (σ.sign : ℂ) * (C * rightIntegral) := by
        exact legLoop_readout_connected D g j A s.pick xs ys ds s.sourceSlots W κ σ hc hm
      rw [hReadT, hReadS, hInt]
      have hSign : B.wickSign * (τ.sign : ℂ) =
          (∏ v, ((π v).sign : ℂ)) * (A.wickSign * (σ.sign : ℂ)) :=
        routeB_legAllocation_permutedWickSign s π σ
      calc
        _ = (B.wickSign * (τ.sign : ℂ)) * (C * rightIntegral) := by ring
        _ = _ := by rw [hSign]; ring
    · have hm' := mt hColour.mpr hm
      rw [legLoop_readout_zero D g j B t.pick xt yt dt t.sourceSlots V κ τ (.inr hm'),
        legLoop_readout_zero D g j A s.pick xs ys ds s.sourceSlots W κ σ (.inr hm), mul_zero,
        mul_zero, mul_zero]
  · have hc' : (diracWickContractionGraph B.blackVertex B.whiteVertex τ).reachableSetoid ≠ ⊤ := by
      rwa [hG]
    rw [legLoop_readout_zero D g j B t.pick xt yt dt t.sourceSlots V κ τ (.inl hc'),
      legLoop_readout_zero D g j A s.pick xs ys ds s.sourceSlots W κ σ (.inl hc), mul_zero,
      mul_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
