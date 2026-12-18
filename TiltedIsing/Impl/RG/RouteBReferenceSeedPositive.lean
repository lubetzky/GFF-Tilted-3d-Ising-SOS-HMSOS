-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferenceSeedReciprocal
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.W4B1OrdinarySector
public import TiltedIsing.Impl.Reference.W4B1LabelAtoms
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import Mathlib.Tactic

/-! # Prepared plane readout of the positive-source Route B seed -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

private theorem positivePrepared (D : AdaptedInfraredCutoffData) (g : ℝ)
    (v : SelectedPlaneWords) (f n : ℕ) (hn : 1 ≤ n)
    (β : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3) :
    prepared D g 0 v f n β col = (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) • v f n β col := by
  cases n with
  | zero => omega
  | succ n =>
    cases f with
    | zero => simp [prepared]
    | succ f =>
      cases f with
      | zero => simp [prepared]
      | succ f => cases f <;> simp [prepared]

private theorem integralMappedSum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] (M : ι → VectorMeasure X ℂ) (hM : ∀ i, IsFiniteMeasure (M i).variation)
    (e : X ≃ᵐ Y) (F : Y → ℂ) (hF : Measurable F) (hNorm : ∀ y, ‖F y‖ ≤ 1) :
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; (∑ i, M i).map e]) =
      ∑ i, ∫ᵛ x, F (e x) ∂[ContinuousLinearMap.mul ℝ ℂ; M i] := by
  rw [VectorMeasure.integral_map_equiv]
  apply VectorMeasure.integral_finsetSum_vectorMeasure
  intro i _
  haveI := hM i
  exact Integrable.of_bound (C := 1) (hF.comp e.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hNorm (e x))

private theorem permPhase (D : AdaptedInfraredCutoffData) {f n : ℕ} (hf : 2 ≤ f)
    (p : (Fin f ⊕ Fin n) → ℝ × ℝ) (π : Equiv.Perm (Fin f)) (x : Pos f n) :
    let s := nativeUVC3LatticeSlots f n hf
    planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => n) (v := 0)
        (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (referenceWickCenterMomentum ∘ p) (x ∘ Sum.map π.symm id) =
      ∏ i, o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
        (packet7C3Parameters D).chartInv (p (s (routeBReferenceFieldPerm hf π i)))) (x (s i)) := by
  intro s
  unfold planeLeafPhase
  simp only [Function.comp_apply, packet9RouteBReferenceSeed_centerPhase]
  apply (Fintype.prod_equiv (s.trans (Equiv.sumCongr π (Equiv.refl (Fin n))))
    _ _ ?_).symm
  intro i
  have h : s (routeBReferenceFieldPerm hf π i) = Equiv.sumCongr π (Equiv.refl (Fin n)) (s i) :=
    s.apply_symm_apply _
  rw [h]
  cases hs : s i <;> simp [hs]

private theorem normalizedSeedLeaf (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f)
    (col : Fin n → Fin 3) (χ τ : Fin f → Bool) (p : (Fin f ⊕ Fin n) → ℝ × ℝ) :
    let B : SelectedPlaneWords := fun f n β col =>
      (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) •
        packet9RouteBReferencePlaneSeed D g c V hfin f n β col
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    let s := nativeUVC3LatticeSlots f n hf
    let W (π : Equiv.Perm (Fin f)) (θ : Fin n → Bool) :=
      routeBReferenceUVMeasure D g V f n hf θ (fun l => (χ (π l), !τ (π l))) (hfin _ _ _ _ _)
    let weight (θ : Fin n → Bool) :=
      ∏ i, packet9ChiralityTransport D c (col i) (θ i) /
        ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if θ i then 1 else -1))
    (∑ δ : Fin f → JetMultiIndex,
      let β := fun l => ((χ l, τ l), δ l)
      receiverLeaf D (U f n β col) (selectedPlaneDirections ∘ β)
        (referenceWickCenterMomentum ∘ p)) =
      (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) * (n.factorial : ℂ) *
        ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
          ∑ θ, weight θ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
            ((packet7InitialRadius D / 2)⁻¹ • (packet7C3Parameters D).chartInv
              (p (s (routeBReferenceFieldPerm hf π i)))) (x (s i)))
            ∂[ContinuousLinearMap.mul ℝ ℂ; W π θ]) := by
  classical
  intro B U s W weight
  let δ₀ : Fin f → JetMultiIndex := fun _ => JetMultiIndex.zero
  rw [Finset.sum_eq_single δ₀]
  · let z : ℂ := (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2)
    let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => n) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) (referenceWickCenterMomentum ∘ p)
    let E (π : Equiv.Perm (Fin f)) : Pos f n ≃ᵐ Pos f n :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) (Equiv.sumCongr π (Equiv.refl (Fin n)))
    have hE (π) (x : Pos f n) : E π x = x ∘ Sum.map π.symm id := by
      funext l
      let e := Equiv.sumCongr π (Equiv.refl (Fin n))
      have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ × ℝ) x (e.symm l)
      rw [e.apply_symm_apply] at h
      exact h.trans (by cases l <;> rfl)
    have hF : Measurable F := measurable_planeLeafPhase _ _ _
    have hNorm (x) : ‖F x‖ ≤ 1 :=
      (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => n) (v := 0)
        (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (referenceWickCenterMomentum ∘ p) x).le
    have hPrep (π : Equiv.Perm (Fin f)) :
        B f n (fun l => ((χ (π l), !τ (π l)), δ₀ (π l))) col =
          z • ∑ θ, ((n.factorial : ℂ) * weight θ) • W π θ := by
      dsimp only [B]
      rw [packet9RouteBReferencePlaneSeed_apply _ _ _ _ _ hf he]
      simp [δ₀, z, weight, W]
    let M (π : Equiv.Perm (Fin f)) := ∑ θ, ((n.factorial : ℂ) * weight θ) • W π θ
    have hW (π θ) : IsFiniteMeasure (W π θ).variation :=
      referencePlanar_endpointSeries_finite _ (hfin _ _ _ _ _)
    have hScaled (π θ) : IsFiniteMeasure (((n.factorial : ℂ) * weight θ) • W π θ).variation := by
      haveI := hW π θ
      rw [VectorMeasure.variation_smul]
      infer_instance
    have hM (π) : IsFiniteMeasure (M π).variation := by
      haveI : IsFiniteMeasure (∑ θ, (((n.factorial : ℂ) * weight θ) • W π θ).variation) := by
        constructor
        rw [Measure.finsetSum_apply]
        exact ENNReal.sum_lt_top.mpr fun θ _ => (hScaled π θ).measure_univ_lt_top
      exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
    have hMap (π) : IsFiniteMeasure ((M π).map (E π)).variation := by
      haveI := hM π
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have hU : U f n (fun l => ((χ l, τ l), δ₀ l)) col =
        ∑ π, (((π.sign : ℂ) / (f.factorial : ℂ)) * z) • (M π).map (E π) := by
      unfold U
      apply Finset.sum_congr rfl
      intro π _
      have hMapFun : (fun x : Pos f n => x ∘ Sum.map π.symm id) = E π := (funext (hE π)).symm
      rw [hPrep π, hMapFun, VectorMeasure.map_smul, smul_smul]
    simp only [receiverLeaf, planeLeafSymbolTerm, Function.comp_apply, δ₀,
      selectedPlaneDirections, JetMultiIndex.zero, Pi.zero_apply, List.replicate_zero, List.nil_append,
      planeDerivFactor, List.map_nil, List.prod_nil, Finset.prod_const_one, one_mul, planeLeafReadout]
    change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U f n (fun l => ((χ l, τ l), δ₀ l)) col]) = _
    rw [hU, VectorMeasure.integral_finsetSum_vectorMeasure]
    · have hπ (π : Equiv.Perm (Fin f)) :
          (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
              (((π.sign : ℂ) / (f.factorial : ℂ)) * z) • (M π).map (E π)]) =
            (((π.sign : ℂ) / (f.factorial : ℂ)) * z) *
              ∑ θ, ((n.factorial : ℂ) * weight θ) *
                ∫ᵛ x, F (E π x) ∂[ContinuousLinearMap.mul ℝ ℂ; W π θ] := by
        haveI := hMap π
        rw [integral_complex_smul_vectorMeasure _ _ _ hF hNorm]
        rw [show M π = ∑ θ, ((n.factorial : ℂ) * weight θ) • W π θ from rfl,
          integralMappedSum _ (hScaled π) (E π) F hF hNorm]
        congr 1
        apply Finset.sum_congr rfl
        intro θ _
        haveI := hW π θ
        exact integral_complex_smul_vectorMeasure _ _ _ (hF.comp (E π).measurable)
          (fun x => hNorm (E π x))
      simp_rw [hπ, hE]
      have hPhase (π : Equiv.Perm (Fin f)) (x : Pos f n) := permPhase D hf p π x
      simp_rw [F, hPhase, mul_assoc, ← Finset.mul_sum]
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro θ _
      ring
    · intro π _
      haveI := hMap π
      haveI : IsFiniteMeasure ((((π.sign : ℂ) / (f.factorial : ℂ)) * z) •
          (M π).map (E π)).variation := by
        rw [VectorMeasure.variation_smul]
        infer_instance
      exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
        (Filter.Eventually.of_forall hNorm)
  · intro δ _ hδ
    have hz (π : Equiv.Perm (Fin f)) : ¬ ∀ l, δ (π l) = JetMultiIndex.zero := by
      intro h
      apply hδ
      funext l
      simpa only [Equiv.apply_symm_apply] using h (π.symm l)
    have h0 : U f n (fun l => ((χ l, τ l), δ l)) col = 0 := by
      simp only [U, B,
        packet9RouteBReferencePlaneSeed_apply _ _ _ _ _ hf he, ite_eq_right (hz _), smul_zero,
        VectorMeasure.map_zero, Finset.sum_const_zero]
    simp [h0, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
  · simp

/-- At every positive source length, the first prepared Route B symbol
equals the projected UV plane readout in the conserving sector and
vanishes on nonzero reciprocal momentum. -/
theorem packet9RouteBReferenceSeed_hasSum_positive
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : 1 ≤ n)
    (col : Fin n → Fin 3) (χ τ : Fin f → Bool) (p : Fin f → ℝ × ℝ)
    (η : Fin n → ℝ × ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let s := nativeUVC3LatticeSlots f n hf
    let α l := ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1
    let z := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ i, η i
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    let μ := Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l))
      (referenceWickCenterMomentum ∘ η)
    V.PinnedViaUV D →
    (∑ l, referenceFlavorCharge (α l)) = 0 →
    (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell 0) →
    (∀ i, ‖η i‖ ≤ b) →
    InfraredReciprocalMomentum z →
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) =>
      let x := y.2.val ∘ s.symm
      let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
      Q.sourcePrepared 0 (List.ofFn e) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (x (.inr i))))
      (if z = 0 then ((f.factorial : ℂ) / n.factorial) * (packet7C3SeedPhysicalFactor D f : ℂ) *
        ∑ δ : Fin f → JetMultiIndex,
          let β := fun l => ((χ l, τ l), δ l)
          receiverLeaf D (U f n β col) (selectedPlaneDirections ∘ β) μ
       else 0) := by
  classical
  intro D Z Q s α z B U μ hPin hCharge hBand hη hRec
  have h := packet9RouteBReferenceSeed_hasSum_sampled A b g c V hfin hf he hn col α p η
    hb hbπ hPin hCharge hBand hη hRec
  change HasSum _ (if z = 0 then _ else 0) at h
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at h ⊢
    let q := Sum.elim (fun l => jetLabelSign (α l) • p l) η
    have hm : μ = referenceWickCenterMomentum ∘ q := by
      funext i
      cases i <;> rfl
    have hlabel : packet7C3SeedLabelEquiv D f (fun l => referenceTorus_jetToLabel (α l)) =
        fun l => (χ l, !τ l) := by
      funext l
      let a (k : Fin f) := (routeBVacuumJetLegEquiv D).symm ((χ k, τ k), JetMultiIndex.zero)
      have hk := routeBVacuumJetLabel_seedColour D a l
      change (packet7C3SeedLabelEquiv D f (fun k => referenceTorus_jetToLabel (α k))) l =
        (χ l, !τ l)
      simpa only [a, Equiv.apply_symm_apply] using hk
    have hU (β : Fin f → SelectedPlaneLeg) : U f n β col =
        ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
          (((1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) : ℂ) •
            packet9RouteBReferencePlaneSeed D g c V hfin f n
              (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
                (fun x => x ∘ Sum.map π.symm id) := by
      simp only [U, B, positivePrepared _ _ _ _ _ hn]
    simp_rw [hm, hU]
    rw [normalizedSeedLeaf D g c V hfin hf he col χ τ q]
    convert h using 1
    rw [hlabel]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnorm (a d S : ℂ) :
        (f.factorial : ℂ) / n.factorial * d * (a * (n.factorial : ℂ) * S) =
          (a * ((f.factorial : ℂ) * d)) * S := by
      field_simp
    exact hnorm _ _ _
  · rw [ite_eq_right hz] at h ⊢
    exact h

/-- Before the kinetic subtraction, the projected empty-word plane seed
has the normalized ordinary continuum symbol. -/
theorem packet9RouteBReferenceSeed_normalizedLeaf_ordinary
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (n : ℕ) (he : Even (n+2)) (χ τ : Fin (n+2) → Bool)
    (p : Fin (n+2) → ℝ × ℝ) :
    let α l := ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1
    let q := Sum.elim (fun l => jetLabelSign (α l) • p l) Fin.elim0
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (((1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) : ℂ) •
          packet9RouteBReferencePlaneSeed D g c V hfin f n
            (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
              (fun x => x ∘ Sum.map π.symm id)
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    ((n+2).factorial : ℂ) * (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
        (∑ δ : Fin (n+2) → JetMultiIndex,
          let β := fun l => ((χ l, τ l), δ l)
          receiverLeaf D (U (n+2) 0 β Fin.elim0) (selectedPlaneDirections ∘ β)
            (referenceWickCenterMomentum ∘ q)) =
      (1 + nativeStepRatio D g 0)⁻¹ ^ ((n+2) / 2) *
        o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D ν) (n+1) α p := by
  classical
  intro α q U ν
  have hf : 2 ≤ n + 2 := by omega
  have hW (a : Fin (n+2) → Bool × Bool) :
      IsFiniteMeasure (routeBReferenceUVMeasure D g V (n+2) 0 hf Fin.elim0 a
        (hfin _ _ _ _ _)).variation :=
    referencePlanar_endpointSeries_finite _ (hfin _ _ _ _ _)
  have hν (a) : IsFiniteMeasure (ν (n+2) a).variation := by
    let := hW a
    simp only [ν, dite_eq_left hf, VectorMeasure.variation_smul]
    infer_instance
  have hχ (θ : Fin 0 → Bool) : θ = Fin.elim0 := Subsingleton.elim _ _
  have hlabel (l) : planeColourOfLabel D (α l) = (χ l, !τ l) := by
    let a k := (routeBVacuumJetLegEquiv D).symm ((χ k, τ k), JetMultiIndex.zero)
    have h := routeBVacuumJetLabel_seedColour D a l
    rw [show (fun i => referenceTorus_jetToLabel (a i).1) =
        referenceTorus_jetToLabel ∘ (fun i => (a i).1) from rfl,
      seedLabelEquiv_jetToLabel_eq_planeColour] at h
    simpa only [a, Equiv.apply_symm_apply] using h
  rw [normalizedSeedLeaf D g c V hfin hf he Fin.elim0 χ τ q,
    endpointSymbol_physical_eq_planeFourier D ν n he α p hν]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Finset.univ_unique, Finset.sum_singleton,
    Finset.prod_of_isEmpty, hχ, hlabel, ν, dite_eq_left hf]
  let s := nativeUVC3LatticeSlots (n+2) 0 hf
  have hPhase (π : Equiv.Perm (Fin (n+2))) (x : Pos (n+2) 0) :
      (∏ i, o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
        (packet7C3Parameters D).chartInv (q (s (routeBReferenceFieldPerm hf π i)))) (x (s i))) =
      ∏ k, o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
        (packet7C3Parameters D).chartInv (jetLabelSign (α (π k)) • p (π k))) (x (.inl k)) := by
    let F (k : Fin (n+2) ⊕ Fin 0) :=
      o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
        (packet7C3Parameters D).chartInv (q (Equiv.sumCongr π (Equiv.refl (Fin 0)) k))) (x k)
    calc
      _ = ∏ k, F k := Fintype.prod_equiv s _ _ (fun i => by
        change _ = F (s i)
        rw [show s (routeBReferenceFieldPerm hf π i) =
          Equiv.sumCongr π (Equiv.refl (Fin 0)) (s i) from s.apply_symm_apply _])
      _ = _ := by rw [Fintype.prod_sum_type]; simp [F, q]
  dsimp only [s] at hPhase
  simp_rw [hPhase]
  let C : ℂ := packet7C3SeedPhysicalFactor D (n+2)
  have hIntegral (π : Equiv.Perm (Fin (n+2))) :=
    @integral_complex_smul_vectorMeasure _ _
      (routeBReferenceUVMeasure D g V (n+2) 0 hf Fin.elim0
        (fun k => (χ (π k), !τ (π k))) (hfin _ _ _ _ _)) (hW _) C
      (planeOrdinaryPhase D (α ∘ π) (p ∘ π))
      (measurable_planeOrdinaryPhase D _ _) (norm_planeOrdinaryPhase_le D _ _)
  dsimp only [C] at hIntegral
  simp only [planeOrdinaryPhase, Function.comp_apply] at hIntegral
  simp_rw [hIntegral, one_mul]
  have pull (S : Equiv.Perm (Fin (n+2)) → ℂ) :
      (∑ π, (π.sign : ℂ) * (C * S π)) = C * ∑ π, (π.sign : ℂ) * S π := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  dsimp only [C] at pull
  rw [pull]
  have hfac : ((n+2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNorm (a d S : ℂ) :
      ((n+2).factorial : ℂ) * d * (a * (((n+2).factorial : ℂ)⁻¹ * S)) =
        a * (d * S) := by
    field_simp
  exact hNorm _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
