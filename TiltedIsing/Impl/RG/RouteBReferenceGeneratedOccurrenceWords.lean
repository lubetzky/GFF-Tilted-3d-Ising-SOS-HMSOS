-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConnectedShapeSeries
public import TiltedIsing.Impl.RG.RouteBReferenceUnaryShapeSeries
public import TiltedIsing.Impl.RG.RouteBReferenceHistoryIntegrability

/-! # The degree-summed coefficient table of the actual generating rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The field-positive generating occurrences of one source order. -/
abbrev Packet9RouteBPositiveOccurrence (m : ℕ) :=
  Σ f : {n : ℕ // 0 < n}, Σ out : Fin f.val → SelectedPlaneLeg, SelectedPlaneShape (m := m) out

private theorem occurrenceArity_split_surjective (m : ℕ) :
    Function.Surjective (Sum.elim
      (fun x : Packet9RouteBUnaryOccurrence m =>
        (⟨x.1,x.2.1,x.2.2.val⟩ : Packet9RouteBPositiveOccurrence m))
      (fun x : Packet9RouteBConnectedOccurrence m =>
        (⟨x.1,x.2.1,x.2.2.val⟩ : Packet9RouteBPositiveOccurrence m))) := by
  rintro ⟨n,out,d⟩
  by_cases h : d.r = 0
  · exact ⟨.inl ⟨n,out,⟨d,h⟩⟩,rfl⟩
  · exact ⟨.inr ⟨n,out,⟨d,Nat.pos_of_ne_zero h⟩⟩,rfl⟩

/-- Sum the actual generating occurrences over all outgoing
degrees at the retained field price. The resulting table carries their
signed setwise sums with their original field pin and the weighted
variation bound on the individual occurrence rows. -/
theorem packet9RouteB_generatedOccurrenceWords_and_rowMass_of_degreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ a A : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let t := 2*(16*B/Γ)
        0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
        0 < a → a+4*Real.sqrt Γ ≤ A → a+A/4 ≤ A → Γ ≤ (A/4)^2 →
        ∀ (U : SelectedPlaneWords) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) → t*C 0 < 1/2 →
        (∀ m, m ≤ M →
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity M κ A 1 j U ⟨f,m,v⟩) ≤ ENNReal.ofReal (C m)) →
        ∃ δ : ℝ, 0 < δ ∧
          let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
          E < ⊤ ∧ ∀ m, m ≤ M →
            let I := (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m
            let p (x : I) : SectorWord m := ⟨x.2.1.val,x.2.2.1,x.1⟩
            let μ (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
            nativeJetPlaneFamilyMass (fun x => (p x).1) κ a R R
              (fun x => selectedPlaneDirections ∘ (p x).2.1) μ < ⊤ ∧
            ∃ V : ∀ q : SectorWord m, VM q.1 m,
              (∀ q F, MeasurableSet F → HasSum (fun x : p ⁻¹' {q} =>
                (cast (congrArg (fun y : SectorWord m => VM y.1 m)
                  (show p x.val = q from x.property)) (μ x.val)) F) (V q F)) ∧
              ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
                nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ a R R
                  (fun q => selectedPlaneDirections ∘ q.2.1) V ≤
                (3 : ℝ≥0∞)^m * (2*E + 32 * (2 : ℝ≥0∞)^(m+2) * (ENNReal.ofReal t * E^2)) := by
  obtain ⟨B,κ₀,hB,hκ₀,H⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  let Γ := max 1 (16*(384/Real.pi^2))
  refine ⟨B,Γ,κ₀,hB,le_max_left ..,hκ₀,?_⟩
  intro i g κ a A j M D R t hκ hCap hz ha hRes hReserve hGram U C hC hSmall hDegree
  have hΓ : 1 ≤ Γ := le_max_left ..
  have hΓ' : 16*(384/Real.pi^2) ≤ Γ := le_max_right ..
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := (by positivity : 0 < a+4*Real.sqrt Γ).trans_le hRes
  have ht : 0 ≤ t := by dsimp [t]; positivity [zero_lt_one.trans_le hΓ]
  obtain ⟨δ,hδ,hE,hδSmall⟩ :=
    packet9RouteB_boundedActivity_of_degreeSums M j κ A t ht U C hC hSmall hDegree
  refine ⟨δ,hδ,hE,?_⟩
  let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
  intro m hm I p μ
  have hInput (f l : ℕ) (hf : Even f) (hf' : 2 ≤ f) (hl : l ≤ M)
      (β : Fin f → SelectedPlaneLeg) (c : Fin l → Fin 3) :
      IsFiniteMeasure (U f l β c).variation ∧
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U f l β c).variation) < ⊤ := by
    let mass := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U f l β c).variation
    let e := (A*Real.sqrt R)^f * R^((∑ v, (selectedPlaneDirections (β v)).length)+l) /
      R^2 * δ^l / l.factorial
    have he : 0 < e := by dsimp [e]; positivity
    have h := (ENNReal.le_tsum (⟨f,l,β,c⟩ : PlaneInputIndex)).trans_lt hE
    change boundedSourceInputActivity M κ A δ j U ⟨f,l,β,c⟩ < ⊤ at h
    rw [boundedSourceInputActivity, ite_eq_left ⟨hf,by omega,hl⟩] at h
    change ENNReal.ofReal e * mass < ⊤ at h
    have hMass : mass < ⊤ := by
      by_contra! hTop
      rw [top_le_iff.mp hTop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr he).ne'] at h
      exact (lt_irrefl _) h
    let : Nonempty (Fin f ⊕ Fin l) := ⟨.inl ⟨0,by omega⟩⟩
    have hVar : (U f l β c).variation Set.univ ≤ mass := by
      rw [← lintegral_one]
      exact lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y))
    exact ⟨⟨hVar.trans_lt hMass⟩,hMass⟩
  let dirs (x : I) := selectedPlaneDirections ∘ (p x).2.1
  let total := nativeJetPlaneFamilyMass (fun x => (p x).1) κ a R R dirs μ
  let normWeight := (ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)
  let bound := 2*E + 32 * (2 : ℝ≥0∞)^(m+2) * (ENNReal.ofReal t * E^2)
  have hBound : normWeight * total ≤ (3 : ℝ≥0∞)^m * bound := by
    unfold total nativeJetPlaneFamilyMass
    rw [ENNReal.tsum_prod']
    simp_rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' _ : Fin m → Fin 3, bound := by
        refine ENNReal.tsum_le_tsum fun col => ?_
        rw [ENNReal.tsum_mul_left]
        let F (x : Packet9RouteBPositiveOccurrence m) :=
          ENNReal.ofReal ((a*Real.sqrt R)^x.1.val *
            R^(ordinaryJetOrder (selectedPlaneDirections ∘ x.2.1)+m)/R^2) *
            shapeMajorant B κ j U col x.2.2
        refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum (g := F) fun x => ?_)).trans ?_
        · unfold F
          rw [mul_pow]
          refine mul_le_mul' le_rfl ?_
          exact (H i g j M κ U hκ hCap hz hInput x.2.1 col (.inl ⟨0,x.1.property⟩) hm x.2.2).2
        · refine (mul_le_mul' le_rfl
            (ENNReal.tsum_le_tsum_comp_of_surjective (occurrenceArity_split_surjective m) F)).trans ?_
          rw [ENNReal.summable.tsum_sum ENNReal.summable, mul_add]
          exact add_le_add
            (packet9RouteB_unaryShapes_degreeMass_le hm j κ a A B Γ δ ha.le hA hB.le
              (zero_le_one.trans hΓ) hδ.le hΓ' hReserve hGram U col)
            (packet9RouteB_connectedShapes_degreeMass_le hm j κ a A B Γ δ ha.le hB.le hΓ hΓ'
              hδ.le hRes U col hδSmall.le)
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hTotal : total < ⊤ := by
    have hb : (3 : ℝ≥0∞)^m * bound < ⊤ := by unfold bound; finiteness
    have hw : normWeight ≠ 0 := by
      unfold normWeight
      rw [div_eq_mul_inv]
      exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne')
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    by_contra! ht'
    rw [top_le_iff.mp ht', ENNReal.mul_top hw] at hBound
    exact (not_le_of_gt hb) hBound
  obtain ⟨V,hRead,hMass⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ a R hκ ha hR p (fun x => x.2.1.property) dirs μ (fun _ => rfl) hTotal
  exact ⟨hTotal,V,hRead,(mul_le_mul' le_rfl hMass).trans hBound⟩

/-- Sum the actual generating occurrences over all outgoing
degrees at the retained field price. The resulting table carries their
signed setwise sums with their original field pin. -/
theorem packet9RouteB_generatedOccurrenceWords_of_degreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ a A : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let t := 2*(16*B/Γ)
        0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
        0 < a → a+4*Real.sqrt Γ ≤ A → a+A/4 ≤ A → Γ ≤ (A/4)^2 →
        ∀ (U : SelectedPlaneWords) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) → t*C 0 < 1/2 →
        (∀ m, m ≤ M →
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity M κ A 1 j U ⟨f,m,v⟩) ≤ ENNReal.ofReal (C m)) →
        ∃ δ : ℝ, 0 < δ ∧
          let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
          E < ⊤ ∧ ∀ m, m ≤ M →
            let I := (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m
            let p (x : I) : SectorWord m := ⟨x.2.1.val,x.2.2.1,x.1⟩
            let μ (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
            ∃ V : ∀ q : SectorWord m, VM q.1 m,
              (∀ q F, MeasurableSet F → HasSum (fun x : p ⁻¹' {q} =>
                (cast (congrArg (fun y : SectorWord m => VM y.1 m)
                  (show p x.val = q from x.property)) (μ x.val)) F) (V q F)) ∧
              ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
                nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ a R R
                  (fun q => selectedPlaneDirections ∘ q.2.1) V ≤
                (3 : ℝ≥0∞)^m * (2*E + 32 * (2 : ℝ≥0∞)^(m+2) * (ENNReal.ofReal t * E^2)) := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := packet9RouteB_generatedOccurrenceWords_and_rowMass_of_degreeSums P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i g κ a A j M D R t hκ hCap hz ha hRes hReserve hGram U C hC hSmall hDegree
  obtain ⟨δ,hδ,hE,hWords⟩ := H i g κ a A j M hκ hCap hz ha hRes hReserve hGram U C hC hSmall hDegree
  exact ⟨δ,hδ,hE,fun m hm => (hWords m hm).2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
