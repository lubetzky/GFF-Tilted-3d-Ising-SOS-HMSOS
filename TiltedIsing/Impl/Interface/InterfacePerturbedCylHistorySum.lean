-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalEnergy

/-! # A complete history is a lower history with a third-stage family (over `P`)

Over the cylinder of `P` (vertical step hypotheses `CylNoVerticalPeriod`, `CylFiniteIndex`), the map
`X ↦ (X.lower, X.verticalDefects)` embeds the complete histories with old footprints in a window `W`
into the pairs (lower history with component footprints in `W`, allowed third-stage family), the
weight `e^{-t E(X)}` is `e^{-t E_{12}} ∏ e^{-t ΔE_δ}` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ}

/-- The excess of a complete history splits into the lower excess and the vertical drops. -/
theorem CylCompleteHistory.excess_eq_sum (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (X : CylCompleteHistory P φ hφ) :
    X.excess = X.lower.excess + ∑ d ∈ X.verticalDefects,
      ((cylEnergy P d.configuration : ℝ) - cylEnergy P X.lower.finalSurface) := by
  rw [CylCompleteHistory.excess_eq_stages]
  congr 1
  have h := cylVerticalFamily_energy hinj hfin X.lower.finalPeriodic.1 X.lower.finalPeriodic.2
    X.lower.finalSos X.verticalDefects X.verticalNonempty X.verticalSeparated
  rw [← X.interfaceIsPatch] at h
  exact h

theorem CylCompleteHistory.ext_of_lower_vertical {X Y : CylCompleteHistory P φ hφ}
    (hl : X.lower = Y.lower) (hv : HEq X.verticalDefects Y.verticalDefects) : X = Y := by
  cases X with
  | mk lowerX vX vneX vsepX iX iaX ipX vtX =>
    cases Y with
    | mk lowerY vY vneY vsepY iY iaY ipY vtY =>
      simp only at hl
      subst hl
      have hv' : vX = vY := eq_of_heq hv
      subst hv'
      have : iX = iY := ipX.trans ipY.symm
      subst this
      rfl

theorem sigma_subtype_heq {A : Type} {T : A → Type} {p : ∀ a, T a → Prop} {a b : A}
    {x : {t : T a // p a t}} {y : {t : T b // p b t}}
    (h : (⟨a, x⟩ : Σ a, {t : T a // p a t}) = ⟨b, y⟩) : HEq x.1 y.1 := by
  cases h
  rfl

/-- The lower histories with all component footprints (carried to `φ`) in the window `Wq`. -/
abbrev CylLowerIn (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
    (Wq : Set (QuotientOrientedFace (cylQuotient P hinj hfin))) :=
  {h : CylTwoStepHistory P φ hφ //
    ∀ C : (cylHistoryOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (cylQuotient P hinj hfin) '' cylHistoryFootprint h C ⊆ Wq}

/-- Complete histories with old footprints in `W` embed into pairs (lower history in `W`, allowed
third-stage family), preserving the weight. -/
theorem cylHistorySum_le (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) (t : ℝ)
    (W : Set (CylOrientedFace P)) (Wq : Set (QuotientOrientedFace (cylQuotient P hinj hfin)))
    (hWq : cylFaceEquiv hinj hfin '' W ⊆ Wq) :
    (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W},
        ENNReal.ofReal (Real.exp (-t * X.1.excess))) ≤
      ∑' h : CylLowerIn hinj hfin φ hφ Wq,
        ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ∑' F : {F : Finset (CylAxisDefect P 2 h.1.finalSurface) //
              CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ Wq F},
            ∏ d ∈ F.1, cylVerticalWeight t h.1.finalSurface d := by
  have hwin : ∀ (S : Set OrientedReferenceFace), cylOrientedFace P '' S ⊆ W →
      quotientOrientedFace (cylQuotient P hinj hfin) '' S ⊆ Wq := by
    rintro S hS _ ⟨r, hr, rfl⟩
    exact hWq ⟨cylOrientedFace P r, hS ⟨r, hr, rfl⟩, cylFaceEquiv_cylOrientedFace hinj hfin r⟩
  have hlow : ∀ X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W},
      ∀ C : (cylHistoryOverlapGraph X.1.lower).ConnectedComponent,
        quotientOrientedFace (cylQuotient P hinj hfin) '' cylHistoryFootprint X.1.lower C ⊆ Wq := by
    intro X C
    apply hwin
    refine (Set.image_mono ?_).trans (X.2 ((cylInterfaceBaseOverlapGraph X.1.lower
      X.1.verticalDefects).connectedComponentMk (Sum.inl C)))
    intro r hr
    refine Set.mem_iUnion₂.mpr ⟨Sum.inl C, ?_, hr⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hfam : ∀ X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W},
      CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ Wq X.1.verticalDefects := by
    intro X
    refine ⟨X.1.verticalNonempty, X.1.verticalSeparated, ?_⟩
    intro d hd
    apply hwin
    refine (Set.image_mono ?_).trans (X.2 ((cylInterfaceBaseOverlapGraph X.1.lower
      X.1.verticalDefects).connectedComponentMk (Sum.inr ⟨d, hd⟩)))
    intro r hr
    refine Set.mem_iUnion₂.mpr ⟨Sum.inr ⟨d, hd⟩, ?_, ?_⟩
    · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    · change r ∈ axisReferenceFootprint 2 φ (nbhd2 (cylAxisSupportLift P 2 d.support))
      rw [axisReferenceFootprint_vertical]
      exact hr
  let Φ : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W} →
      Σ h : CylLowerIn hinj hfin φ hφ Wq,
        {F : Finset (CylAxisDefect P 2 h.1.finalSurface) //
          CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ Wq F} :=
    fun X => ⟨⟨X.1.lower, hlow X⟩, ⟨X.1.verticalDefects, hfam X⟩⟩
  have hΦ : Function.Injective Φ := by
    intro X Y hXY
    have hl : X.1.lower = Y.1.lower := congrArg (fun a => a.1.1) hXY
    have hv : HEq X.1.verticalDefects Y.1.verticalDefects :=
      sigma_subtype_heq (A := CylLowerIn hinj hfin φ hφ Wq)
        (T := fun h => Finset (CylAxisDefect P 2 h.1.finalSurface))
        (p := fun h F => CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ Wq F) hXY
    exact Subtype.ext (CylCompleteHistory.ext_of_lower_vertical hl hv)
  let w : (Σ h : CylLowerIn hinj hfin φ hφ Wq,
        {F : Finset (CylAxisDefect P 2 h.1.finalSurface) //
          CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ Wq F}) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (Real.exp (-t * p.1.1.excess)) *
      ∏ d ∈ p.2.1, cylVerticalWeight t p.1.1.finalSurface d
  have hw : ∀ X, ENNReal.ofReal (Real.exp (-t * X.1.excess)) = w (Φ X) := by
    intro X
    change _ = ENNReal.ofReal (Real.exp (-t * X.1.lower.excess)) *
      ∏ d ∈ X.1.verticalDefects, cylVerticalWeight t X.1.lower.finalSurface d
    rw [CylCompleteHistory.excess_eq_sum hinj hfin X.1]
    unfold cylVerticalWeight
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
    congr 2
    rw [← Finset.mul_sum]
    ring
  calc (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W},
        ENNReal.ofReal (Real.exp (-t * X.1.excess)))
      = ∑' X, w (Φ X) := tsum_congr hw
    _ ≤ ∑' p, w p := ENNReal.tsum_comp_le_tsum_of_injective hΦ w
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun h => ?_
      rw [← ENNReal.tsum_mul_left]

/-- Third stage summed: the complete-history sum with old footprints in `W` is at most
`e^{ε_t |W|}` times the lower-history sum at the shifted temperature `t - ε_t` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`];
the lower sum is the object of the remaining two stages). -/
theorem cylHistorySum_le_lowerSum :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
        (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
        (W : Finset (CylOrientedFace P)),
        (W : Set _) ⊆ cylOrientedFace P '' orientedReferenceFaces φ →
        (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn (W : Set _)},
            ENNReal.ofReal (Real.exp (-t * X.1.excess))) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * W.card)) *
            ∑' h : CylLowerIn hinj hfin φ hφ
              ((W.image (cylFaceEquiv hinj hfin) : Finset _) : Set _),
              ENNReal.ofReal (Real.exp (-(t - C * Real.exp (-t / 64)) * h.1.excess)) := by
  obtain ⟨C, t₀, hC, hbound⟩ := cylThirdStage_lowerHistoryBound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P hinj hfin φ hφ hperφ hendsφ W hWφ
  let Wq : Finset (QuotientOrientedFace (cylQuotient P hinj hfin)) :=
    W.image (cylFaceEquiv hinj hfin)
  have hWq : (Wq : Set _) = cylFaceEquiv hinj hfin '' (W : Set _) := by
    simp [Wq, Finset.coe_image]
  have hWqs : cylFaceEquiv hinj hfin '' (W : Set _) ⊆ (Wq : Set _) := hWq.ge
  have hWqφ : (Wq : Set _) ⊆ cylQuotientFaces hinj hfin φ := by
    rw [hWq]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hWφ hw
    exact ⟨r, hr, rfl⟩
  have hcard : Wq.card = W.card := Finset.card_image_of_injective _ (cylFaceEquiv hinj hfin).injective
  refine (cylHistorySum_le hinj hfin t (W : Set _) (Wq : Set _) hWqs).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun h => ?_
  have hth := hbound t ht P hinj hfin φ hφ hperφ hendsφ h.1 Wq hWqφ h.2
  rw [hcard] at hth
  calc ENNReal.ofReal (Real.exp (-t * h.1.excess)) * _
      ≤ ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * ((W.card : ℝ) + h.1.excess))) :=
        mul_le_mul' le_rfl hth
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring

end
end TiltedIsing.Impl.Interface
end

/-!
## Third-stage summation (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`])

```lean
theorem cylHistorySum_le_lowerSum :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube)
      (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) (φ : Cube → Bool)
      (hφ : IsMonotoneSurface φ) (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
      (W : Finset (CylOrientedFace P)), (W : Set _) ⊆ cylOrientedFace P '' orientedReferenceFaces φ →
      (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn (W : Set _)},
          ENNReal.ofReal (Real.exp (-t * X.1.excess))) ≤
        ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * W.card)) *
          ∑' h : CylLowerIn hinj hfin φ hφ (image of W), ENNReal.ofReal (Real.exp (-(t - ε_t) * h.1.excess))
```

* The complete histories are those over the monotone reference `φ` of the cylinder of `P`, with old
  footprints (assigned footprints carried to `φ`) in `W`; `CylLowerIn` are the lower histories whose
  component footprints lie in the same window. Constants uniform in `P, φ, W` (no `N_3/N_0` bound).
* This is the one-step estimate behind `eq:history-patch-recursion`: "the one-step bound multiplies
  the weight by at most `e^{ε_t(|W|+E)}`. Absorbing `e^{ε_t E}` into `e^{-tE}` and summing gives"
  `F_{j+1,t}(W) ≤ e^{ε_t|W|} F_{j,t-ε_t}(W)`, here with `E = E_{12}` and `u = t - ε_t`. The remaining lower sum
  (stages 1 and 2) is NOT bounded here.
-/

