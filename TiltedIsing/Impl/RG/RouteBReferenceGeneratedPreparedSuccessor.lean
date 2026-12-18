-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOccurrenceWords
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingScalePrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference

/-! # A generating successor at the common prepared field price -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private noncomputable def generatedOccurrenceFibreEquiv {m f : ℕ} (hf : 0 < f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    SelectedPlaneShape (m := m) β ≃
      {x : (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m //
        (⟨x.2.1.val,x.2.2.1,x.1⟩ : SectorWord m) = ⟨f,β,col⟩} :=
  Equiv.ofBijective (fun d => ⟨(col,⟨⟨f,hf⟩,β,d⟩),rfl⟩) (by
    constructor
    · intro d d' hh
      have h := congrArg (fun x => x.val.2) hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
    · rintro ⟨⟨c,⟨⟨n,hn⟩,β',d⟩⟩,h⟩
      change (⟨n,β',c⟩ : SectorWord m) = ⟨f,β,col⟩ at h
      obtain ⟨h₁,h₂⟩ := Sigma.mk.inj_iff.mp h
      subst n
      have h₂' : (β',c) = (β,col) := eq_of_heq h₂
      have hβ : β' = β := congrArg Prod.fst h₂'
      have hc : c = col := congrArg Prod.snd h₂'
      subst β'
      subst c
      exact ⟨d,rfl⟩)

private theorem generatedOccurrenceFibre_hasSum {m f : ℕ} (hf : 0 < f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (row : ∀ x : (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m, VM x.2.1.val m)
    (F : Set (Pos f m)) (v : ℂ) :
    let p (x : (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m) : SectorWord m :=
      ⟨x.2.1.val,x.2.2.1,x.1⟩
    let q : SectorWord m := ⟨f,β,col⟩
    HasSum (fun x : p ⁻¹' {q} => (cast (congrArg (fun y : SectorWord m => VM y.1 m)
      (show p x.val = q from x.property)) (row x.val)) F) v →
    HasSum (fun d : SelectedPlaneShape (m := m) β => row (col,⟨⟨f,hf⟩,β,d⟩) F) v := by
  intro p q h
  let e := generatedOccurrenceFibreEquiv hf β col
  exact (e.hasSum_iff.mpr h).congr_fun fun _ => rfl

private theorem generatedOccurrenceFibre_variation_lt_top {m f : ℕ} (hf : 0 < f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (row : ∀ x : (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m, VM x.2.1.val m) :
    let p (x : (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m) : SectorWord m :=
      ⟨x.2.1.val,x.2.2.1,x.1⟩
    let q : SectorWord m := ⟨f,β,col⟩
    (∑' i : p ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (row i.val)).variation Set.univ) < ⊤ →
    (∑' d : SelectedPlaneShape (m := m) β, (row (col,⟨⟨f,hf⟩,β,d⟩)).variation Set.univ) < ⊤ := by
  intro p q h
  let mass (i : p ⁻¹' {q}) :=
    (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (row i.val)).variation Set.univ
  let e := generatedOccurrenceFibreEquiv hf β col
  have hs : (∑' d, mass (e d)) = ∑' i, mass i := e.tsum_eq mass
  rw [← hs] at h
  exact h

/-- A generated plane successor at one common prepared field price,
with the setwise sum and finite total variation on its original shapes. -/
theorem packet9RouteB_generatedPreparedSuccessor_and_rowMass_of_degreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ‖nativeStepRatio D g (j+1)‖ ≤ 1/9 →
        0 < A → 16*Real.sqrt Γ ≤ A →
        ∀ (U : SelectedPlaneWords) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) → (2*(16*B/Γ))*C 0 < 1/2 →
        (∀ m, m ≤ M →
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity M κ A 1 j U ⟨f,m,v⟩) ≤ ENNReal.ofReal (C m)) →
        ∃ V : SelectedPlaneWords,
          (∀ m, m ≤ M → ∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
            (F : Set (Pos f m)), MeasurableSet F →
            HasSum (fun d : SelectedPlaneShape (m := m) β =>
              selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) F) (V f m β col F)) ∧
          (∀ m, m ≤ M → ∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3),
            (∑' d : SelectedPlaneShape (m := m) β,
              (selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)).variation Set.univ) < ⊤) ∧
          ∀ m, m ≤ M →
            (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
              boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,m,v⟩) < ⊤ := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := packet9RouteB_generatedOccurrenceWords_and_rowMass_of_degreeSums P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i g κ A j M D hκ hCap hz hz' hA hRes U C hC hSmall hDegree
  let a := 3*A/4
  let R := ((2 : ℝ)^j)⁻¹
  let t := 2*(16*B/Γ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hReserve : a + 4*Real.sqrt Γ ≤ A := by dsimp [a]; linarith
  have hGram : Γ ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith [Real.sqrt_nonneg Γ]) _
  obtain ⟨δ,hδ,hE,hTable⟩ := H i (g : ℂ) κ a A j M hκ hCap hz ha hReserve
    (by dsimp [a]; linarith) hGram U C hC hSmall hDegree
  let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
  have hFiniteTable (m : ℕ) (hm : m ≤ M) :
      ∃ V : ∀ q : SectorWord m, VM q.1 m,
        (∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
          (F : Set (Pos f m)), MeasurableSet F →
          HasSum (fun d : SelectedPlaneShape (m := m) β =>
            selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) F) (V ⟨f,β,col⟩ F)) ∧
        nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ a R R
          (fun q => selectedPlaneDirections ∘ q.2.1) V < ⊤ := by
    obtain ⟨V,hV,hMass⟩ := (hTable m hm).2
    refine ⟨V,?_,?_⟩
    · intro f hf β col F hF
      exact generatedOccurrenceFibre_hasSum hf β col
        (fun x => selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩))
        F (V ⟨f,β,col⟩ F) (hV ⟨f,β,col⟩ F hF)
    · have hWeight : ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) ≠ 0 := by
        rw [div_eq_mul_inv]
        exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne')
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      have hBound : (3 : ℝ≥0∞)^m *
          (2*E + 32 * (2 : ℝ≥0∞)^(m+2) * (ENNReal.ofReal t * E^2)) < ⊤ := by finiteness
      by_contra! hTop
      rw [top_le_iff.mp hTop, ENNReal.mul_top hWeight] at hMass
      exact (not_le_of_gt hBound) hMass
  choose table hRead hMass using hFiniteTable
  let V : SelectedPlaneWords := fun f m β col =>
    if hm : m ≤ M then table m hm ⟨f,β,col⟩ else 0
  refine ⟨V,?_,?_,?_⟩
  · intro m hm f hf β col F hF
    simpa only [V, dite_eq_left hm] using hRead m hm f hf β col F hF
  · intro m hm f hf β col
    let I := (Fin m → Fin 3) × Packet9RouteBPositiveOccurrence m
    let p (x : I) : SectorWord m := ⟨x.2.1.val,x.2.2.1,x.1⟩
    let row (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    have hFibre := finiteWindowPlaneFibre_variation_sum_lt_top_of_mass κ a R hκ ha
      (by dsimp [R]; positivity) p (fun x => x.2.1.property)
      (fun x => selectedPlaneDirections ∘ (p x).2.1) row (fun _ => rfl) (hTable m hm).1
      ⟨f,β,col⟩
    exact generatedOccurrenceFibre_variation_lt_top hf β col row hFibre
  · intro m hm
    have hInput : (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        boundedSourceInputActivity M κ a 1 j V ⟨f,m,v⟩) < ⊤ := by
      refine lt_of_le_of_lt ?_ (hMass m hm)
      unfold nativeJetPlaneFamilyMass
      rw [ENNReal.tsum_sigma']
      refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun v => ?_
      unfold boundedSourceInputActivity
      dsimp only
      split
      · simp only [V, dite_eq_left hm, one_pow, mul_one, mul_pow, ordinaryJetOrder, Function.comp_apply]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))
      · exact bot_le
    refine (packet9RouteBReference_preparedDegreeSum_next_le_of_quarterReserve D g j M m κ A hκ hA.le hz' V).trans_lt ?_
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInput, by split <;> simp⟩

/-- A generated plane successor at one common prepared field price,
with the setwise sum on precisely its original ordered shapes. -/
theorem packet9RouteB_generatedPreparedSuccessor_of_degreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        0 ≤ κ → κ ≤ κ₀ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ‖nativeStepRatio D g (j+1)‖ ≤ 1/9 →
        0 < A → 16*Real.sqrt Γ ≤ A →
        ∀ (U : SelectedPlaneWords) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) → (2*(16*B/Γ))*C 0 < 1/2 →
        (∀ m, m ≤ M →
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity M κ A 1 j U ⟨f,m,v⟩) ≤ ENNReal.ofReal (C m)) →
        ∃ V : SelectedPlaneWords,
          (∀ m, m ≤ M → ∀ f (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
            (F : Set (Pos f m)), MeasurableSet F →
            HasSum (fun d : SelectedPlaneShape (m := m) β =>
              selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) F) (V f m β col F)) ∧
          ∀ m, m ≤ M →
            (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
              boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,m,v⟩) < ⊤ := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := packet9RouteB_generatedPreparedSuccessor_and_rowMass_of_degreeSums P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i g κ A j M D hκ hCap hz hz' hA hRes U C hC hSmall hDegree
  obtain ⟨V,hRead,_,hMass⟩ := H i g κ A j M hκ hCap hz hz' hA hRes U C hC hSmall hDegree
  exact ⟨V,hRead,hMass⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
