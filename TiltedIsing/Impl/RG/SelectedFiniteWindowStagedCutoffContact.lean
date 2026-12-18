-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneContactLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContacts
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePretrimPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedKineticPassage
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactFibreSum
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactRead
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # A common pretrim price for moving plane contacts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The absolute price for one undivided plane contact is linear in the
pretrim mass of its cut. It can therefore be used with an envelope on the
individual cuts. -/
theorem finiteWindowGroupedPlaneOrdinaryContact_enorm_le_of_rawPrice
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (U : SelectedPlaneWords)
    {r : ℕ} (p : FiniteWindowGroupedCutIndex r) (lab : NativePositionLocalLabel 0)
    (e : ℝ≥0∞) (he : e < ⊤) :
    let R := ((2 : ℝ)^j)⁻¹
    let K := finiteWindowGroupedCut p.1 p.2
    let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.1 k).2)
    let Y := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p
    nativePositionPlaneLabelMass κ a R dirs Y ≤ e →
    ‖finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab ⟨r,p⟩‖ₑ ≤
      (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) * e := by
  classical
  intro R K dirs Y hPrice
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num) (n := j))
  let trim := K.trim (fun k => selectedPlaneDirections ∘ (p.1 k).2)
    (nativePositionSourceDegree_le 0)
  let W (y : Pos K.degree 0) := referencePlanar_steinerWeight κ (R • y)
  letI : Nonempty (Slots K.degree 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  let cost := a^K.degree * (Real.sqrt R)^K.degree * R^(ordinaryJetOrder dirs) / R^2
  have hcost : 0 < cost := by dsimp [cost]; positivity
  have hMassPrice : ENNReal.ofReal cost * (∫⁻ y, W y ∂Y.variation) ≤ e := by
    simpa only [nativePositionPlaneLabelMass, Fin.val_zero, Nat.add_zero] using hPrice
  have hY : (∫⁻ y, W y ∂Y.variation) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (hMassPrice.trans_lt he).ne
      (ENNReal.ofReal_pos.mpr hcost).ne'
  letI : IsFiniteMeasure Y.variation := ⟨by
    rw [← lintegral_one]
    exact (lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y))).trans_lt hY⟩
  letI : IsFiniteMeasure (0 : VM K.degree 0).variation := ⟨by simp⟩
  have hBound := nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
    trim R κ a hR hR₁ hκ ha K.degree_pos K.colors Y 0 hY (by simp)
  have hScaled (n : ℕ) :
      ENNReal.ofReal ((a^n * R^2)⁻¹) *
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder dirs)) =
      ENNReal.ofReal ((a^n)⁻¹) * ENNReal.ofReal cost := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [cost]
    rw [mul_pow]
    field_simp [hR.ne', ha.ne']
  have hClear (l : NativePositionLocalLabel 0)
      (hl : l = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 l = 2) :
      nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors 1 0 l = 0 := by
    have h := nativePositionOrdinaryPlaneContact_hasSum_of_setwiseFibre (I := Fin 0)
      trim R κ hR hR₁ hκ K.degree_pos K.colors Fin.elim0 0
      (by simp) (by intro E hE; simp) l hl
    simpa using h.tsum_eq.symm
  have hRead (l : NativePositionLocalLabel 0) (c : ℝ≥0∞) (n : ℕ)
      (hl : l = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 l = 2)
      (h : ‖nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors 1 Y l -
          nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors 1 0 l‖ₑ ≤
        c * ENNReal.ofReal ((a^n * R^2)⁻¹) *
          (ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder dirs)) *
            (∫⁻ y, W y ∂Y.variation))) :
      ‖finiteWindowGroupedPlaneOrdinaryContact D z 1 j U l ⟨r,p⟩‖ₑ ≤
        (c * ENNReal.ofReal ((a^n)⁻¹)) * e := by
    rw [hClear l hl, sub_zero, mul_assoc c, ← mul_assoc _ _ (∫⁻ y, W y ∂Y.variation),
      hScaled, mul_assoc, ← mul_assoc c] at h
    exact h.trans (mul_le_mul' le_rfl hMassPrice)
  cases lab with
  | inl l =>
      exact (hRead (.inl l) 72 2 (Or.inr rfl)
        (by simpa only [sub_zero] using hBound.2 (.inl l) rfl)).trans
          (mul_le_mul' le_add_self le_rfl)
  | inr β =>
      by_cases hβ : β = nativePositionLocalQuarticColors
      · subst β
        exact (hRead (.inr nativePositionLocalQuarticColors) 24 4 (Or.inl rfl)
          (by simpa only [sub_zero] using hBound.1)).trans
            (mul_le_mul' le_self_add le_rfl)
      · rw [finiteWindowGroupedPlaneOrdinaryContact_quartic_eq_zero_of_ne D z 1 j U ⟨r,p⟩ β hβ]
        simp

/-- At a common summable pretrim price, the full signed plane contact
converges with the prepared words and the two ratios. The subtraction
uses the limit of the same outgoing ratio. -/
theorem finiteWindowGroupedPlaneContacts_tsum_tendsto_of_wordVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ a : ℝ), 0 < κ → κ ≤ κ₀ → 0 < a →
      ∀ {ι : Type} (l : Filter ι) (z Z : ι → ℂ) (z₀ Z₀ : ℂ)
        (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords)
        (M : SelectedScalarInputWord → ℝ≥0∞)
        (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass {f : ℕ} (μ : VM f 0) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      let cutMass (z : ℂ) (Y : SelectedPlaneWords) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
        let K := finiteWindowGroupedCut p.2.1 p.2.2
        let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        nativePositionPlaneLabelMass κ a R dirs
          (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) Y p.2)
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ ≤ 1/4 → Tendsto z l (𝓝 z₀) →
      (∀ᶠ x in l, ‖z x‖ ≤ 1/4) → 1 + Z₀ ≠ 0 → Tendsto Z l (𝓝 Z₀) →
      (∀ q, M q < ⊤) → (∀ q, mass (word V q) ≤ M q) →
      (∀ᶠ x in l, ∀ q, mass (word (U x) q) ≤ M q) →
      (∀ q, Tendsto (fun x => mass (word (U x) q - word V q)) l (𝓝 0)) →
      (∑' p, E p) < ⊤ → (∀ᶠ x in l, ∀ p, cutMass (z x) (U x) p ≤ E p) →
      ∀ lab : NativePositionLocalLabel 0,
        Tendsto (fun x => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z x) (1 + Z x) j (U x) lab p)
          - finiteWindowKineticContacts (Z x) 0 lab) l
          (𝓝 ((∑' p, finiteWindowGroupedPlaneOrdinaryContact D z₀ (1 + Z₀) j V lab p)
            - finiteWindowKineticContacts Z₀ 0 lab)) := by
  classical
  obtain ⟨κ₀,hκ₀,H⟩ := finiteWindowGroupedPlaneContact_tendsto_of_movingInput_and_ratios P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ a hκ hκcap ha ι l z Z z₀ Z₀ U V M E D R word mass cutMass
    hg hz₀ hz hGuard hZ₀ hZ hFinite hV hU hDiff hE hPrice lab
  let C := 24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)
  have hCut (p : Σ r, FiniteWindowGroupedCutIndex r) :
      Tendsto (fun x => finiteWindowGroupedPlaneOrdinaryContact D (z x) 1 j (U x) lab p)
        l (𝓝 (finiteWindowGroupedPlaneOrdinaryContact D z₀ 1 j V lab p)) := by
    let cap := ∑ k : Fin (p.1+1), M (p.2.1 k)
    have hCap : cap < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hFinite (p.2.1 k)
    have hLe (k : Fin (p.1+1)) : M (p.2.1 k) ≤ cap :=
      Finset.single_le_sum (f := fun t : Fin (p.1+1) => M (p.2.1 t))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    exact H i g j κ hκ hκcap p.2 l z z₀ hz₀ U V cap hCap lab (fun _ => 1) 1 one_ne_zero
      tendsto_const_nhds hg hz hGuard (fun k => (hV _).trans (hLe k))
      (hU.mono fun _ hx k => (hx _).trans (hLe k)) (fun k => hDiff (p.2.1 k))
  have hCE : (∑' p, C * E p) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by dsimp [C]; finiteness) hE.ne
  have hBound : ∀ᶠ x in l, ∀ p,
      ‖finiteWindowGroupedPlaneOrdinaryContact D (z x) 1 j (U x) lab p‖ₑ ≤ C * E p :=
    hPrice.mono fun x hx p => finiteWindowGroupedPlaneOrdinaryContact_enorm_le_of_rawPrice
      D (z x) j κ a hκ ha (U x) p.2 lab (E p) ((ENNReal.le_tsum p).trans_lt hE) (hx p)
  have hSum := tendsto_tsum_of_enorm_le_envelope _ _ _ hCE hBound hCut
  have hScale (v ζ : ℂ) (Y : SelectedPlaneWords) :
      (∑' p, finiteWindowGroupedPlaneOrdinaryContact D v ζ j Y lab p) =
        ζ⁻¹ ^ (nativePositionLocalWordLabels.degree 0 lab / 2) *
          (∑' p, finiteWindowGroupedPlaneOrdinaryContact D v 1 j Y lab p) := by
    rw [← tsum_mul_left]
    congr 1
    funext p
    exact nativePositionContactAmplitude_eq_rescale _ _ _ ζ _ lab
  have hScaled (x : ι) := hScale (z x) (1 + Z x) (U x)
  simp only [hScaled, hScale z₀ (1 + Z₀) V]
  apply ((((hZ.const_add 1).inv₀ hZ₀).pow _).mul hSum).sub
  rcases lab with ⟨β, _ | ⟨field, axis⟩⟩ | β
  · simpa only [finiteWindowKineticContacts, Fin.cases_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  · change Tendsto (fun x => if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1
      then (1 + Z x)⁻¹ * Z x *
        (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1)) else 0)
      l (𝓝 (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then
        (1 + Z₀)⁻¹ * Z₀ * (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1)) else 0))
    by_cases h : field = 1 ∧ β = nativePositionLocalPairColors (β 0).1
    · simp only [ite_eq_left h]
      exact (((hZ.const_add 1).inv₀ hZ₀).mul hZ).mul_const _
    · simpa only [ite_eq_right h] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  · simpa only [finiteWindowKineticContacts, Fin.cases_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))

/-- The geometric cut price of the incoming words is a single summable
pretrim envelope for all plane evaluations in the ratio disc. -/
theorem finiteWindowGroupedPlaneRawEnvelope_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (κ a A : ℝ) (j : ℕ)
      (M : PlaneInputIndex → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let x := ∑' q, envelopeActivity A 1 j M q
      0 ≤ κ → κ ≤ κ₀ → 0 < a → 0 < A → a+A/4 ≤ A →
      Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      (∀ q, M q < ⊤) → x < ⊤ → ENNReal.ofReal (2*(B/Γ))*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      ∃ E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞, (∑' p, E p) < ⊤ ∧
        ∀ (z : ℂ) (U : SelectedPlaneWords), ‖z‖ < 1/4 →
        (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
          (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
            ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
            M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
        ∀ p : Σ r, FiniteWindowGroupedCutIndex r,
          let K := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
          nativePositionPlaneLabelMass κ a R dirs
            (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2) ≤ E p := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedOrdinaryCut_planeLabelMass_le_of_wordPrice P
  obtain ⟨C,hC,HS⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le_of_quarterReserve
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i κ a A j M D R x hκ hκcap ha hA hDegree hGram hConn hM hx hSmall
  let E (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  have hSum := HS j a A B Γ ha.le hA hB.le hΓ hDegree hGram hConn M hSmall
  exact ⟨E,hSum.trans_lt (by finiteness), fun z U hz hWord p =>
    H i z κ a j hκ hκcap hz ha U M hM hWord p⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
