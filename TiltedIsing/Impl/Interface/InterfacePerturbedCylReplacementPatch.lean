-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalGas
public import TiltedIsing.Impl.Interface.ReplacementPatchFirstFiber
public import TiltedIsing.Impl.Interface.FirstFiberUniformBudget

/-! # Face orbits, area and the replacement patch over an arbitrary period map

The cylinder analogue of `ReplacementPatchCarrier.lean`, `ReplacementPatch.lean` and
`ReplacementPatchFirstFiber.lean`: for `P` as in `InterfacePerturbedCylQuotient.lean` the face orbits
of a `P`-periodic configuration with vertical ends are finite in number `cylEnergy P σ`, the
replacement patch `W^S = (W ∩ S) ∪ (S \ φ)` has `|W| + E(S) - E(φ)` elements when `φ \ S ⊆ W`, and
the third-stage first-fibre gas over `S` with footprints in `W` is at most
`exp(ε_t (|W| + E(S) - E(φ)))` (the proof of Proposition 3.25 [`prop:interface-positive-budget`], over `Γ_M` by the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {hinj : CylNoVerticalPeriod P}
  {hfin : CylFiniteIndex P}

/-- Face orbits of a configuration on the generic quotient carrier of `P`. -/
def cylQuotientFaces (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (σ : Cube → Bool) : Set (QuotientOrientedFace (cylQuotient P hinj hfin)) :=
  quotientOrientedFace (cylQuotient P hinj hfin) '' orientedReferenceFaces σ

theorem quotientOrientedFace_eq_iff (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (r r' : OrientedReferenceFace) :
    quotientOrientedFace (cylQuotient P hinj hfin) r =
      quotientOrientedFace (cylQuotient P hinj hfin) r' ↔
    (∃ t : Λ, r.1.1 = r'.1.1 + P t) ∧ r.1.2 = r'.1.2 ∧ r.2 = r'.2 := by
  constructor
  · intro h
    have h1 := congrArg (fun f => f.1.1) h
    have h2 := congrArg (fun f => f.1.2) h
    have h3 := congrArg (fun f => f.2) h
    simp only [quotientOrientedFace] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp h1
    have hmem' : r.1.1 - r'.1.1 ∈ P.range := by
      rw [← cylQuotient_physicalPeriods hinj hfin]; exact hmem
    obtain ⟨t, ht⟩ := hmem'
    exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨⟨t, ht⟩, h2, h3⟩
    unfold quotientOrientedFace
    refine Prod.ext (Prod.ext ?_ h2) h3
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [cylQuotient_physicalPeriods hinj hfin]
    exact ⟨t, by rw [ht]; abel⟩

/-- For a `P`-periodic configuration, face-orbit membership is membership of the lift. -/
theorem mem_cylQuotientFaces_iff {σ : Cube → Bool} (hper : CylPeriodic P σ)
    (r : OrientedReferenceFace) :
    quotientOrientedFace (cylQuotient P hinj hfin) r ∈ cylQuotientFaces hinj hfin σ ↔
      r ∈ orientedReferenceFaces σ := by
  constructor
  · rintro ⟨r', hr', he⟩
    obtain ⟨⟨t, ht⟩, h2, h3⟩ := (quotientOrientedFace_eq_iff hinj hfin r' r).mp he
    obtain ⟨⟨b, j⟩, o⟩ := r
    obtain ⟨⟨c', j'⟩, o'⟩ := r'
    simp only at ht h2 h3
    subst h2 h3
    obtain ⟨hpl, hspin⟩ := hr'
    simp only [IsReferencePlaquette] at hpl hspin
    have e1 : σ c' = σ b := by rw [ht]; exact hper t b
    have e2 : σ (c' + TiltedIsing.unitVec j') = σ (b + TiltedIsing.unitVec j') := by
      rw [ht, add_right_comm]; exact hper t _
    exact ⟨by
      show σ b ≠ σ (b + TiltedIsing.unitVec j')
      rw [← e1, ← e2]; exact hpl, by
      show σ b = o'
      rw [← e1]; exact hspin⟩
  · intro hr
    exact ⟨r, hr, rfl⟩

theorem cylParamBonds_finite {σ : Cube → Bool} (hends : HasVerticalEnds σ) :
    (cylParamBonds hinj hfin σ).Finite := by
  haveI : Finite (TransverseQuotientSites (cylQuotient P hinj hfin)) :=
    transverseQuotientSites_finite _
  have hsub : cylParamBonds hinj hfin σ ⊆
      ⋃ a : TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3,
        (fun z : ℤ => (a.1, a.2, z)) '' cylParamLevels hinj hfin σ a.1 a.2 := by
    rintro ⟨v, j, z⟩ hz
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨(v, j), z, hz, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.finite_iUnion fun a : TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3 => ?_
  exact (cylParamLevels_finite hinj hfin hends a.1 a.2).image (fun z : ℤ => (a.1, a.2, z))

/-- The face orbits of a `P`-periodic configuration with vertical ends are finite in number
`cylEnergy P σ` (the area of the surface per fundamental domain). -/
theorem cylQuotientFaces_finite_ncard {σ : Cube → Bool} (hper : CylPeriodic P σ)
    (hends : HasVerticalEnds σ) :
    (cylQuotientFaces hinj hfin σ).Finite ∧
      (cylQuotientFaces hinj hfin σ).ncard = cylEnergy P σ := by
  let F' : Set (CylOrientedFace P) := cylOrientedFace P '' orientedReferenceFaces σ
  have hF : cylQuotientFaces hinj hfin σ = cylFaceEquiv hinj hfin '' F' := by
    unfold cylQuotientFaces
    simp only [F', Set.image_image]
    rfl
  have himg : Prod.fst '' F' =
      (fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ P.range), b.2)) ''
        {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)} := by
    ext ⟨m, j⟩
    constructor
    · rintro ⟨f, ⟨q, hq, rfl⟩, hf⟩
      refine ⟨q.1, hq.1, ?_⟩
      have : ((QuotientAddGroup.mk q.1.1 : Cube ⧸ P.range), q.1.2) = (m, j) := by
        simpa [cylOrientedFace] using hf
      exact this
    · rintro ⟨b, hb, hbm⟩
      exact ⟨cylOrientedFace P (b, σ b.1), ⟨(b, σ b.1), ⟨hb, rfl⟩, rfl⟩, by
        simpa [cylOrientedFace] using hbm⟩
  have hinjOn : Set.InjOn Prod.fst F' := by
    rintro f ⟨q, hq, rfl⟩ g ⟨q', hq', rfl⟩ hfg
    obtain ⟨⟨c, j⟩, o⟩ := q
    obtain ⟨⟨c', j'⟩, o'⟩ := q'
    have h1 : (QuotientAddGroup.mk c : Cube ⧸ P.range) = QuotientAddGroup.mk c' ∧ j = j' := by
      simpa [cylOrientedFace] using hfg
    obtain ⟨hmk, rfl⟩ := h1
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hmk
    have hc : c = c' + P t := by rw [ht]; abel
    have hσ : σ c = σ c' := by rw [hc]; exact hper t c'
    have ho : o = o' := by
      have e1 : σ c = o := hq.2
      have e2 : σ c' = o' := hq'.2
      rw [← e1, ← e2, hσ]
    subst ho
    simp [cylOrientedFace, hmk]
  have hfinB : ((fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ P.range), b.2)) ''
        {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}).Finite := by
    rw [cylBondOrbits_eq hinj hfin hper]
    exact (cylParamBonds_finite hends).image _
  have hF'fin : F'.Finite := Set.Finite.of_finite_image (himg ▸ hfinB) hinjOn
  refine ⟨?_, ?_⟩
  · rw [hF]; exact hF'fin.image _
  · rw [hF, Set.ncard_image_of_injective _ (cylFaceEquiv hinj hfin).injective,
      hinjOn.ncard_image.symm, himg]
    rfl

/-- The replacement patch `W^S = (W ∩ S) ∪ (S \ φ)` on face orbits of the cylinder of `P`. -/
def cylReplacementPatch (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (S φ : Cube → Bool) (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin))) :
    Set (QuotientOrientedFace (cylQuotient P hinj hfin)) :=
  (W ∩ cylQuotientFaces hinj hfin S) ∪
    (cylQuotientFaces hinj hfin S \ cylQuotientFaces hinj hfin φ)

/-- `|W^S| = |W| + E(S) - E(φ)` when `φ \ S ⊆ W ⊆ φ` (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/
theorem cylReplacementPatch_finite_card {S φ : Cube → Bool}
    (hperS : CylPeriodic P S) (hendsS : HasVerticalEnds S)
    (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
    (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin)))
    (hWφ : W ⊆ cylQuotientFaces hinj hfin φ)
    (hrem : cylQuotientFaces hinj hfin φ \ cylQuotientFaces hinj hfin S ⊆ W) :
    (cylReplacementPatch hinj hfin S φ W).Finite ∧
      ((cylReplacementPatch hinj hfin S φ W).ncard : ℝ) =
        W.ncard + ((cylEnergy P S : ℝ) - cylEnergy P φ) := by
  obtain ⟨hA, hAc⟩ := cylQuotientFaces_finite_ncard (hinj := hinj) (hfin := hfin) hperφ hendsφ
  obtain ⟨hB, hBc⟩ := cylQuotientFaces_finite_ncard (hinj := hinj) (hfin := hfin) hperS hendsS
  refine ⟨hB.subset (by
    intro x hx
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.1), ?_⟩
  have hc := replacementPatch_ncard_add _ _ W hA hB hWφ hrem
  change (cylReplacementPatch hinj hfin S φ W).ncard +
    (cylQuotientFaces hinj hfin φ).ncard =
    W.ncard + (cylQuotientFaces hinj hfin S).ncard at hc
  rw [hAc, hBc] at hc
  have hcR : ((cylReplacementPatch hinj hfin S φ W).ncard : ℝ) + cylEnergy P φ =
      W.ncard + cylEnergy P S := by exact_mod_cast hc
  linarith

/-- The third-stage first-fibre gas over `S` with footprints (read on `φ`) in `W` is at most
`exp(ε_t (|W| + E(S) - E(φ)))`, with constants uniform in the period map, the references and the
window: the first-fibre part of the proof of Proposition 3.25 [`prop:interface-positive-budget`] on the cylinder of `P`. -/
theorem cylThirdStage_patchBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (S φ : Cube → Bool)
        (hperS : CylPeriodic P S) (hendsS : HasVerticalEnds S) (hantiS : AntitoneIn 2 S)
        (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
        (W : Finset (QuotientOrientedFace (cylQuotient P hinj hfin))),
        (W : Set _) ⊆ cylQuotientFaces hinj hfin φ →
        cylQuotientFaces hinj hfin φ \ cylQuotientFaces hinj hfin S ⊆ (W : Set _) →
        physicalFirstBudgetSum t (cylQuotient P hinj hfin)
            (cylQuotientHeight hinj hfin hperS hendsS) φ (W : Set _) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) *
            ((W.card : ℝ) + ((cylEnergy P S : ℝ) - cylEnergy P φ)))) := by
  obtain ⟨C, t₀, hC, hbound⟩ := interfacePositiveBudget_uniformFirstFiber
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P hinj hfin S φ hperS hendsS hantiS hperφ hendsφ W hWφ hrem
  let Q := cylQuotient P hinj hfin
  let h := cylQuotientHeight hinj hfin hperS hendsS
  have hspin : sosSpin h.1 = S := sosSpin_cylHeight hantiS hendsS
  obtain ⟨hU, hUc⟩ := cylReplacementPatch_finite_card (hinj := hinj) (hfin := hfin)
    hperS hendsS hperφ hendsφ (W : Set _) hWφ hrem
  let B : Finset (QuotientOrientedFace Q) := hU.toFinset
  let Pt := physicalReferencePatch Q h B
  have hBS : (B : Set _) ⊆ quotientOrientedReferenceFaces Q h := by
    intro q hq
    have hqU : q ∈ cylReplacementPatch hinj hfin S φ (W : Set _) := hU.mem_toFinset.mp hq
    have hqS : q ∈ cylQuotientFaces hinj hfin S := by
      rcases hqU with hqU | hqU
      · exact hqU.2
      · exact hqU.1
    change q ∈ quotientOrientedFace Q '' orientedReferenceFaces (sosSpin h.1)
    rw [hspin]
    exact hqS
  have hcard : ((B.card : ℕ) : ℝ) = (W.card : ℝ) + ((cylEnergy P S : ℝ) - cylEnergy P φ) := by
    dsimp only [B]
    rw [← Set.ncard_eq_toFinset_card _ hU]
    rw [hUc, Set.ncard_coe_finset]
  have hcontain : ∀ D ∈ physicalFirstBudgetSupports Q φ (W : Set _),
      thirdStageQuotientFootprint Q h (D : Set _) ⊆
        (fun q : QuotientReferenceFace Q h => q.val) '' (Pt : Set (QuotientReferenceFace Q h)) := by
    intro D hD
    rw [physicalReferencePatch_image Q h B hBS]
    have hfoot := physicalFirstBudgetSupports_footprint Q φ (W : Set _) D hD
    rintro q ⟨r, hr, rfl⟩
    have hr' : r ∈ orientedReferenceFaces S := by
      have := hr.1
      rwa [hspin] at this
    have hrS : quotientOrientedFace Q r ∈ cylQuotientFaces hinj hfin S := ⟨r, hr', rfl⟩
    have hmem : quotientOrientedFace Q r ∈ (B : Set _) := by
      rw [Finset.mem_coe]
      apply hU.mem_toFinset.mpr
      by_cases hp : r ∈ orientedReferenceFaces φ
      · have hrW : r ∈ thirdStageFootprint Q φ (D : Set _) := by
          refine ⟨hp, ?_⟩
          have := hr.2
          exact this
        exact Or.inl ⟨hfoot ⟨r, hrW, rfl⟩, hrS⟩
      · exact Or.inr ⟨hrS, fun he => hp
          ((mem_cylQuotientFaces_iff hperφ r).mp he)⟩
    exact hmem
  have hgas := physicalFirstBudgetSum_le_of_footprintContainment t Q h φ (W : Set _) Pt hcontain
  apply hgas.trans ((hbound t ht Q h Pt).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hPt : (Pt.card : ℝ) ≤ (W.card : ℝ) + ((cylEnergy P S : ℝ) - cylEnergy P φ) := by
    rw [← hcard]
    exact_mod_cast physicalReferencePatch_card_le Q h B
  exact mul_le_mul_of_nonneg_left hPt (by positivity)

end
end TiltedIsing.Impl.Interface
end

/-!
## Third-stage step of `lem:interface-perturbed-auxiliary-sorting`
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], with the replacement patch of the proof of Proposition 3.25 [`prop:interface-positive-budget`])

```lean
theorem cylThirdStage_patchBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (S φ : Cube → Bool) …,
        physicalFirstBudgetSum t (cylQuotient P hinj hfin) (cylQuotientHeight …) φ W ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) *
            ((W.card : ℝ) + ((cylEnergy P S : ℝ) - cylEnergy P φ))))
```

* `P : Λ →+ ℤ³` is the period map (here `g_M`); `hinj`, `hfin` say that the horizontal projection of
  `range P` is injective with finite index (`N_3(M) > 0`, Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). No lower bound on `N_3(M)/N_0`.
* `S` is the lower history's final surface (the stage reference), `φ` the matching surface on which
  the third-stage footprints are read; `W` is the finite window of face orbits with `W ⊆ φ` and
  `φ \ S ⊆ W` (the removed faces of the lower history lie in `W`, the proof of Proposition 3.25 [`prop:interface-positive-budget`]).
* The conclusion is the one-sided bound in the proof of Proposition 3.25 [`prop:interface-positive-budget`]: the footprint-restricted first-fibre gas
  at inverse temperature `t` is at most `exp(ε_t (|W| + E(S) − E(φ)))` with `|W^S| = |W| + E_{12}`
  (`cylReplacementPatch_finite_card`). The constants `C, t₀` precede `P, S, φ, W`.
-/

