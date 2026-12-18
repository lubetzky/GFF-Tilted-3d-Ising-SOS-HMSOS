-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelMixingTransport
public import TiltedIsing.Impl.Ising.ContourKernelLawIdentification
public import TiltedIsing.Impl.Ising.MatchingCylinderBudgets
public import TiltedIsing.Impl.Ising.ContourKernelDeletion

import Mathlib.Tactic

/-! # Bounded-separation comparison for the contour kernel

For nearby windows, compare the reconstructed spin window with the deterministic reference
configuration. The fixed-cube filling budget makes this comparison exponentially small in β
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem matchingSectorBoundedGasAllowedFamily_finite
    {G : ContourGasCarrier} (S : Finset G.Carrier) :
    Finite (GasAllowedFamily (G := G) (S : Set G.Carrier)) := by
  let enc : GasAllowedFamily (G := G) (S : Set G.Carrier) → S.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have henc : Function.Injective enc := by
    intro F F' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun T : S.powerset => T.val) h
  exact Finite.of_injective enc henc

/-- Total activity of contours filling one quotient cube is exponentially small in β. This is
the fixed-cube filling budget transported to the support-based contour carrier. -/
theorem matchingSectorFillingActivity_sum_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (β : ℝ), 1000000 ≤ β →
        ∀ v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M),
          (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M //
              MatchingCylinder.filling γ v = true},
            (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
            ENNReal.ofReal (C * Real.exp (-c * β)) := by
  obtain ⟨C, c, hC, hc, hbudget⟩ := isingFillingBudget
  refine ⟨C, c, hC, hc, ?_⟩
  intro n Θ₁ Θ₂ M β hβ v
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let E := matchingCylinderContourEquiv n Θ₁ Θ₂ M
  let vC : MatchingCylinderCube P := by
    simpa [MatchingCylinderCube, P, contourSectorLattice] using v
  have hvC : vC = v := rfl
  let S : Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
    {γ | MatchingCylinder.filling γ v = true}
  let T : Set (MatchingCylinderContour P) := {δ | δ.filling vC = true}
  let e : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} ≃ T := {
    toFun := fun γ => ⟨E γ.1, by
      change (matchingSectorGeometricContour n Θ₁ Θ₂ M γ.1).filling vC = true
      change MatchingCylinder.filling γ.1 vC = true
      have hγ : MatchingCylinder.filling γ.1 v = true := by
        change MatchingCylinder.filling γ.1 v = true
        exact γ.2
      simpa only [hvC] using hγ⟩
    invFun := fun δ => ⟨E.symm δ.1, by
      change MatchingCylinder.filling
        (matchingCylinderSupportContour n Θ₁ Θ₂ M δ.1) v = true
      rw [matchingCylinderSupportContour_filling, ← hvC]
      have hδ : δ.1.filling vC = true := by
        change δ.1.filling vC = true
        exact δ.2
      exact hδ⟩
    left_inv := by intro γ; apply Subtype.ext; exact E.left_inv γ.1
    right_inv := by intro δ; apply Subtype.ext; exact E.right_inv δ.1 }
  have hactivity (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S}) :
      (contourBoltzmannActivity β γ.1 : ENNReal) =
        ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1)) := by
    have hreal : activity β γ.1 = matchingCylinderContourActivity β (E γ.1) := by
      calc
        activity β γ.1 = activity β (E.symm (E γ.1)) :=
          congrArg (activity β) (E.left_inv γ.1).symm
        _ = matchingCylinderContourActivity β (E γ.1) :=
          matchingCylinderSupportContour_activity n Θ₁ Θ₂ M β (E γ.1)
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (activity β γ.1) = _
    exact congrArg ENNReal.ofReal hreal
  have hpoint (δ : MatchingCylinderContour P) :
      ENNReal.ofReal (matchingCylinderContourActivity β δ) ≤
        matchingCylinderWeightedActivity β (matchingCylinderContourSize δ) := by
    unfold matchingCylinderContourActivity matchingCylinderWeightedActivity
    apply ENNReal.ofReal_le_ofReal
    have hmpos : 0 < matchingCylinderContourSize δ := by
      unfold matchingCylinderContourSize
      exact (Set.ncard_pos δ.boundary_finite).2 δ.boundary_nonempty
    have hm : (1 : ℝ) ≤ (matchingCylinderContourSize δ : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hmpos)
    have hβ0 : 0 ≤ β := by linarith
    have hfactor :
        1 ≤ Real.exp (β / 8 * (matchingCylinderContourSize δ : ℝ)) *
          (matchingCylinderContourSize δ : ℝ) := by
      have hexp : 1 ≤ Real.exp (β / 8 * (matchingCylinderContourSize δ : ℝ)) :=
        Real.one_le_exp_iff.mpr (by positivity)
      calc
        1 = 1 * 1 := by ring
        _ ≤ Real.exp (β / 8 * (matchingCylinderContourSize δ : ℝ)) *
            (matchingCylinderContourSize δ : ℝ) :=
          mul_le_mul hexp hm (by norm_num) (by positivity)
    calc
      Real.exp (-β * (matchingCylinderContourSize δ : ℝ)) =
          Real.exp (-β * (matchingCylinderContourSize δ : ℝ)) * 1 := by ring
      _ ≤ Real.exp (-β * (matchingCylinderContourSize δ : ℝ)) *
          (Real.exp (β / 8 * (matchingCylinderContourSize δ : ℝ)) *
            (matchingCylinderContourSize δ : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor (Real.exp_nonneg _)
      _ = Real.exp (-β * (matchingCylinderContourSize δ : ℝ)) *
          Real.exp (β / 8 * (matchingCylinderContourSize δ : ℝ)) *
            (matchingCylinderContourSize δ : ℝ) := by ring
  have hsum :
      (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S},
        (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
        matchingCylinderFillingSum n Θ₁ Θ₂ M β vC := by
    calc
      _ = ∑' δ : T, ENNReal.ofReal (matchingCylinderContourActivity β δ.1) := by
        calc
          _ = ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S},
              ENNReal.ofReal (matchingCylinderContourActivity β (E γ.1)) := by
            apply tsum_congr
            intro γ
            exact hactivity γ
          _ = ∑' δ : T, ENNReal.ofReal (matchingCylinderContourActivity β δ.1) :=
            e.tsum_eq (fun δ : T =>
              ENNReal.ofReal (matchingCylinderContourActivity β δ.1))
      _ ≤ ∑' δ : T, matchingCylinderWeightedActivity β
            (matchingCylinderContourSize δ.1) :=
        ENNReal.tsum_le_tsum fun δ => hpoint δ.1
      _ = matchingCylinderFillingSum n Θ₁ Θ₂ M β vC := by
        change (∑' δ : {δ : MatchingCylinderContour P // δ.filling vC = true},
          matchingCylinderWeightedActivity β (matchingCylinderContourSize δ.1)) = _
        rfl
  have hbudget := hbudget n Θ₁ Θ₂ M β hβ vC
  change (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S},
      (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
        ENNReal.ofReal (C * Real.exp (-c * β))
  exact hsum.trans hbudget

/- Statement — `matchingSectorFillingActivity_sum_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFillingActivity_sum_le
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (β : ℝ), 1000000 ≤ β →
        ∀ v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M),
          (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M //
              MatchingCylinder.filling γ v = true},
            (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
            ENNReal.ofReal (C * Real.exp (-c * β))
```

- The two absolute constants are quantified before all cylinders, sectors, temperatures, and cubes.
- The fixed cube is `v`; its filling contours are the subtype in the sum.
- The activity is `contourBoltzmannActivity β`.
- The exponential low-temperature bound is the conclusion.
- The matching-cylinder-to-sector contour equivalence preserves filling, mass, and activity.
-/

/-- In a finite compatible contour gas, the probability that some present contour fills a site
of a finite window is bounded by the sum of the fixed-site filling budgets
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteGasFillingWindowEvent_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (β : ℝ), 1000000 ≤ β →
        ∀ (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
          (W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (π : ContourGas.Law
            (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
              (contourSectorHeight n Θ₁ Θ₂ M))
            (contourBoltzmannActivity β)
            (↑S : Set (MatchingSectorContour n Θ₁ Θ₂ M))),
            ContourGas.contourFamilyEventMass π
              (fun F => ∃ v ∈ W, ∃ γ ∈ S,
                MatchingCylinder.filling γ v = true ∧ γ ∈ F.val.val) ≤
              (W.card : ENNReal) *
                ENNReal.ofReal (C * Real.exp (-c * β)) := by
  obtain ⟨C, c, hC, hc, hactivity⟩ := matchingSectorFillingActivity_sum_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro n Θ₁ Θ₂ M β hβ S W π
  classical
  let L : Set (MatchingSectorContour n Θ₁ Θ₂ M) := ↑S
  letI : MeasurableSpace (GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M)) L) := ⊤
  let μ : Measure (GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M)) L) :=
    (lawPMF π).toMeasure
  let E (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
      GasAllowedFamily
        (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M)) L → Prop :=
    fun F => ∃ γ ∈ S, MatchingCylinder.filling γ v = true ∧ γ ∈ F.val.val
  let Eall : GasAllowedFamily
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M)) L → Prop :=
    fun F => ∃ v ∈ W, ∃ γ ∈ S,
      MatchingCylinder.filling γ v = true ∧ γ ∈ F.val.val
  have hcube (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
      ContourGas.contourFamilyEventMass π (E v) ≤
        ENNReal.ofReal (C * Real.exp (-c * β)) := by
    let P : MatchingSectorContour n Θ₁ Θ₂ M → Prop :=
      fun γ => MatchingCylinder.filling γ v = true
    let T : Set (MatchingSectorContour n Θ₁ Θ₂ M) := {γ | γ ∈ S ∧ P γ}
    have hdelete := ContourGas.contourFamilyEventMass_exists_property_le_sum π S P
    have hsubset : T ⊆ {γ : MatchingSectorContour n Θ₁ Θ₂ M | P γ} := by
      intro γ hγ
      exact hγ.2
    have hactivity' :
        (∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ T},
          (contourBoltzmannActivity β γ.1 : ENNReal)) ≤
          ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // P γ},
            (contourBoltzmannActivity β γ.1 : ENNReal) := by
      exact ENNReal.tsum_mono_subtype
        (fun γ : MatchingSectorContour n Θ₁ Θ₂ M =>
          (contourBoltzmannActivity β γ : ENNReal)) hsubset
    have hactivityV := hactivity n Θ₁ Θ₂ M β hβ v
    change ContourGas.contourFamilyEventMass π (E v) ≤ _
    calc
      ContourGas.contourFamilyEventMass π (E v) ≤
          ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S ∧ P γ},
            (contourBoltzmannActivity β γ.1 : ENNReal) := by
        change ContourGas.contourFamilyEventMass π
          (fun F => ∃ γ ∈ S,
            MatchingCylinder.filling γ v = true ∧ γ ∈ F.val.val) ≤ _
        exact hdelete
      _ ≤ ∑' γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // P γ},
            (contourBoltzmannActivity β γ.1 : ENNReal) := by
        simpa [T] using hactivity'
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * β)) := by
        simpa [P] using hactivityV
  have hcubeMeasure (v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
      μ {F | E v F} ≤ ENNReal.ofReal (C * Real.exp (-c * β)) := by
    calc
      μ {F | E v F} = ContourGas.contourFamilyEventMass π (E v) := by
        simpa [μ, L] using contourGasFamilyEventMeasure_eq_top π (E v)
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * β)) := hcube v
  have hunion : μ {F | Eall F} ≤ ∑ v ∈ W, μ {F | E v F} := by
    have hEq : {F | Eall F} = ⋃ v ∈ W, {F | E v F} := by
      ext F
      simp only [Eall, E, Set.mem_setOf_eq, Set.mem_iUnion]
      aesop
    rw [hEq]
    exact MeasureTheory.measure_biUnion_finset_le W (fun v => {F | E v F})
  calc
    ContourGas.contourFamilyEventMass π Eall = μ {F | Eall F} := by
      symm
      simpa [μ, L] using contourGasFamilyEventMeasure_eq_top π Eall
    _ ≤ ∑ v ∈ W, μ {F | E v F} := hunion
    _ ≤ ∑ _v ∈ W, ENNReal.ofReal (C * Real.exp (-c * β)) :=
      Finset.sum_le_sum fun v hv => hcubeMeasure v
    _ = (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- The selected fixed-reference local-limit spin law differs from the deterministic reference
on a finite window with probability at most the filling budget on that window
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimit_referenceEvent_le :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β),
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
              (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W).real
                  {s | s ≠ fun v : W => reference v.val} ≤
                (W.card : ℝ) * C * Real.exp (-c * β) := by
  obtain ⟨C, c, hC, hc, hfill⟩ := matchingSectorFiniteGasFillingWindowEvent_le
  obtain ⟨βT, hβTL, hβTpos, htransport⟩ :=
    matchingSectorFiniteHeightReferenceWindow_tendsto_localLimit
  let β₀ := max (1000000 : ℝ) βT
  have hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_trans hβTL (le_max_right _ _)
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hβTpos (le_max_right _ _)
  refine ⟨β₀, hβ₀L, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM reference W
  classical
  have hβfill : 1000000 ≤ β := le_trans (le_max_left _ _) hβ
  have hβT : βT ≤ β := le_trans (le_max_right _ _) hβ
  let ν := matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
    β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W
  let μheight (H : ℕ) :=
    (matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference W).toMeasure
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : G.Carrier → NNReal := contourBoltzmannActivity β
  let S (H : ℕ) : Finset G.Carrier :=
    matchingSectorFiniteHeightReferenceCutoff M hM H reference
  let π (H : ℕ) := ContourGas.finiteLaw (G := G) z (S H)
  let refW : W → Bool := fun v => reference v.val
  let Eref : Set (W → Bool) := {s | s ≠ refW}
  let f (H : ℕ) : GasAllowedFamily (G := G) (S H : Set G.Carrier) → W → Bool :=
    fun F => contourWindowSpins reference W F.val.val
  let Eall (H : ℕ) : GasAllowedFamily (G := G) (S H : Set G.Carrier) → Prop :=
    fun F => ∃ v ∈ W, ∃ γ ∈ S H,
      MatchingCylinder.filling γ v = true ∧ γ ∈ F.val.val
  letI : ∀ H, MeasurableSpace (GasAllowedFamily (G := G) (S H : Set G.Carrier)) :=
    fun _ => ⊤
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : IsProbabilityMeasure ν := hνprob
  have hμprob (H : ℕ) : IsProbabilityMeasure (μheight H) := by
    dsimp [μheight, matchingSectorFiniteHeightReferenceWindowPMF]
    infer_instance
  letI : ∀ H, IsProbabilityMeasure (μheight H) := hμprob
  have hTV := htransport β hβT n Θ₁ Θ₂ M hM reference W
  have hheight (H : ℕ) :
      (μheight H).real Eref ≤ (W.card : ℝ) * C * Real.exp (-c * β) := by
    letI : Finite (GasAllowedFamily
        (G := G) (S H : Set G.Carrier)) :=
      matchingSectorBoundedGasAllowedFamily_finite (S H)
    letI : Countable (GasAllowedFamily (G := G) (S H : Set G.Carrier)) := by infer_instance
    letI : MeasurableSpace (GasAllowedFamily (G := G) (S H : Set G.Carrier)) := ⊤
    let μgas : Measure (GasAllowedFamily (G := G) (S H : Set G.Carrier)) :=
      (lawPMF (π H)).toMeasure
    have hmeasf : Measurable (f H) := measurable_of_countable _
    have hmap : μgas.map (f H) = μheight H := by
      calc
        μgas.map (f H) = ((lawPMF (π H)).map (f H)).toMeasure := by
          simpa [μgas] using
            (@PMF.toMeasure_map _ _ (f H) (⊤ : MeasurableSpace
              (GasAllowedFamily (G := G) (S H : Set G.Carrier)))
              (inferInstance : MeasurableSpace (W → Bool))
              (lawPMF (π H)) hmeasf)
        _ = μheight H := by
          rfl
    have hpre : (f H) ⁻¹' Eref ⊆ {F | Eall H F} := by
      intro F hF
      by_contra hnot
      apply hF
      funext v
      have hfilter : F.val.val.filter
          (fun γ => MatchingCylinder.filling γ v.val = true) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro γ hγ
        have hmem := (Finset.mem_filter.mp hγ).1
        have hfill := (Finset.mem_filter.mp hγ).2
        have hγS : γ ∈ S H := by
          have hγL := F.property hmem
          exact Finset.mem_coe.mp hγL
        exact hnot ⟨v.val, v.property, γ, hγS, hfill, hmem⟩
      simp [f, contourWindowSpins, refW, hfilter]
    have hgasEvent : μgas {F | Eall H F} ≤
        (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) := by
      have hmass := hfill n Θ₁ Θ₂ M β hβfill (S H) W (π H)
      calc
        μgas {F | Eall H F} =
            ContourGas.contourFamilyEventMass (π H) (Eall H) := by
          simpa [μgas] using contourGasFamilyEventMeasure_eq_top (π H) (Eall H)
        _ ≤ (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) := hmass
    have hpreMeasure : μgas ((f H) ⁻¹' Eref) ≤
        (W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β)) :=
      (measure_mono hpre).trans hgasEvent
    have hmapEvent : μheight H Eref = μgas ((f H) ⁻¹' Eref) := by
      rw [← hmap, Measure.map_apply hmeasf (by
        change MeasurableSet ({refW}ᶜ)
        exact MeasurableSet.compl (measurableSet_singleton refW))]
    have hreal : (μheight H Eref).toReal ≤
        ((W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β))).toReal := by
      rw [hmapEvent]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hpreMeasure
    have hB : 0 ≤ C * Real.exp (-c * β) := by positivity
    change (μheight H Eref).toReal ≤ (W.card : ℝ) * C * Real.exp (-c * β)
    calc
      (μheight H Eref).toReal ≤
          ((W.card : ENNReal) * ENNReal.ofReal (C * Real.exp (-c * β))).toReal := hreal
      _ = (W.card : ℝ) * C * Real.exp (-c * β) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_natCast]
        ring
  have hbound : ∀ H : ℕ,
      (μheight H).real Eref ≤ (W.card : ℝ) * C * Real.exp (-c * β) := hheight
  exact jointLimitTV_limit_event_le μheight ν hTV Eref
    ((W.card : ℝ) * C * Real.exp (-c * β)) hbound

/- Statement — `matchingSectorFixedReferenceLocalLimit_referenceEvent_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimit_referenceEvent_le :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β),
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
              (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W).real
                  {s | s ≠ fun v : W => reference v.val} ≤
                (W.card : ℝ) * C * Real.exp (-c * β)
```

- `W` is the observation window and the exceptional event is disagreement with the deterministic
  reference-spin restriction.
- The filling activity budget is uniform in the cylinder, sector, and cube; deletion and the
  finite union bound give the finite-height estimate.
- Total-variation convergence on `W` transfers that event estimate to the selected local limit.
-/

/-- Bounded separations are controlled by comparison with the deterministic reference spins.
The probability of any disagreement in the union window is the finite-volume filling budget
passed to the local limit (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimit_boundedCovariance :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β),
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                  β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W)
                (fun s : W → Bool =>
                  f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool =>
                  g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β) := by
  obtain ⟨β₀, hβ₀L, C₀, c₀, hβ₀, hC₀, hc₀, hevent⟩ :=
    matchingSectorFixedReferenceLocalLimit_referenceEvent_le
  refine ⟨β₀, hβ₀L, 6 * C₀, c₀, hβ₀, by positivity, hc₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM reference A B f g Bf Bg hBf hBg hf hg
  classical
  let W := A ∪ B
  let ν := matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
    β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W
  let refW : W → Bool := fun v => reference v.val
  let Eref : Set (W → Bool) := {s | s ≠ refW}
  let fW : (W → Bool) → ℝ := fun s =>
    f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s =>
    g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩)
  letI : Fintype (W → Bool) := inferInstance
  letI : Countable (W → Bool) := by infer_instance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : IsProbabilityMeasure ν := hνprob
  have hdisagreement : ν.real Eref ≤
      (W.card : ℝ) * C₀ * Real.exp (-c₀ * β) := by
    simpa [ν, Eref, W, refW] using
      hevent β hβ n Θ₁ Θ₂ M hM reference W
  let refMap : (W → Bool) → W → Bool := fun _ => refW
  have hTV : jointLimitTV ν (ν.map refMap) ≤ 2 * ν.real Eref := by
    have h := jointLimitTV_map_agree_except ν id refMap measurable_id measurable_const
      (by
        change MeasurableSet ({refW}ᶜ)
        exact MeasurableSet.compl (measurableSet_singleton refW))
    simpa [refMap, Measure.map_id] using h
  have hconst : ν.map refMap = Measure.dirac refW := by
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply measurable_const hE]
    by_cases h : refW ∈ E <;> simp [h]
  have hzero : jointLimitCovariance (ν.map refMap) fW gW = 0 := by
    rw [hconst]
    simp [jointLimitCovariance, fW, gW]
  have hboundF : ∀ s, |fW s| ≤ Bf := by
    intro s
    exact hf _
  have hboundG : ∀ s, |gW s| ≤ Bg := by
    intro s
    exact hg _
  have hcov := jointLimit_covariance_sub_le_tv ν (ν.map refMap) fW gW
    Bf Bg hBf hBg hboundF hboundG
  have hdisnonneg : 0 ≤ ν.real Eref := measureReal_nonneg
  have hcoeff : 0 ≤ 6 * Bf * Bg * C₀ := by positivity
  have hcardNat : W.card ≤ A.card + B.card := by
    simpa [W] using Finset.card_union_le A B
  have hcard : (W.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hcardNat
  have hexp : 0 ≤ Real.exp (-c₀ * β) := (Real.exp_pos _).le
  have hcore : (W.card : ℝ) * C₀ * Real.exp (-c₀ * β) ≤
      ((A.card : ℝ) + (B.card : ℝ)) * C₀ * Real.exp (-c₀ * β) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard hC₀.le) hexp
  calc
    |jointLimitCovariance ν fW gW| =
        |jointLimitCovariance ν fW gW - jointLimitCovariance (ν.map refMap) fW gW| := by
          rw [hzero]
          simp
    _ ≤ 3 * Bf * Bg * jointLimitTV ν (ν.map refMap) := hcov
    _ ≤ 3 * Bf * Bg * (2 * ν.real Eref) :=
      mul_le_mul_of_nonneg_left hTV (by positivity)
    _ = 6 * Bf * Bg * ν.real Eref := by ring
    _ ≤ 6 * Bf * Bg * ((W.card : ℝ) * C₀ * Real.exp (-c₀ * β)) :=
      mul_le_mul_of_nonneg_left hdisagreement (by positivity)
    _ ≤ (6 * C₀) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-c₀ * β) := by
      calc
        6 * Bf * Bg * ((W.card : ℝ) * C₀ * Real.exp (-c₀ * β)) ≤
            6 * Bf * Bg * (((A.card : ℝ) + (B.card : ℝ)) * C₀ *
              Real.exp (-c₀ * β)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (6 * C₀) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c₀ * β) := by
          simp only [Nat.cast_add]
          ring

/- Statement — `matchingSectorFixedReferenceLocalLimit_boundedCovariance`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimit_boundedCovariance :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β),
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                  β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W)
                (fun s : W → Bool =>
                  f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool =>
                  g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β)
```

- The root reference spin law is controlled on the union window by `matchingSectorFixedReferenceLocalLimit_referenceEvent_le`.
- `jointLimitTV_map_agree_except` compares the limit window law with its deterministic reference pushforward.
- Covariance continuity in total variation and zero covariance for a point mass give the bound, with `W.card ≤ A.card + B.card`.
-/

/-- The fixed-reference local kernel satisfies the source mixing estimate at every separation:
large separations use the factorized restricted gas, and small separations use the deterministic
reference comparison (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimit_mixing_all_separations :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β),
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B,
                ¬ matchingCylinderDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                  β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W)
                (fun s : W → Bool =>
                  f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool =>
                  g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * d) := by
  obtain ⟨βS, hβSL, CS, cS, hβSpos, hCS, hcS,
      hseparated⟩ := matchingSectorFixedReferenceLocalLimit_mixing_bound
  obtain ⟨βB, hβBL, CB, cB, hβBpos, hCB, hcB,
      hbounded⟩ := matchingSectorFixedReferenceLocalLimit_boundedCovariance
  let β₀ := max βS βB
  have hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_trans hβSL (le_max_left _ _)
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hβSpos (le_max_left _ _)
  let C := CS + CB
  let c := min (cS / 8) (cB / 4)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (by positivity)
  refine ⟨β₀, hβ₀L, C, c, hβ₀pos, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM reference A B d hsep f g Bf Bg hBf hBg hf hg
  have hβS : βS ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  have hβnonneg : 0 ≤ β := le_trans hβ₀pos.le hβ
  let W := A ∪ B
  by_cases hd : 4 ≤ d
  · let r := d / 4
    have hrad : 2 * r + 2 ≤ d := by dsimp [r]; omega
    have hsep' : ∀ a ∈ A, ∀ b ∈ B,
        ¬ matchingCylinderDistanceWithin a b (2 * r + 2) := by
      intro a ha b hb hnear
      exact hsep a ha b hb
        (matchingCylinderDistanceWithin_mono hnear hrad)
    have hlarge := hseparated β hβS n Θ₁ Θ₂ M hM reference A B r hsep'
      f g Bf Bg hBf hBg hf hg
    have hrNat : d ≤ 8 * r := by dsimp [r]; omega
    have hrReal : (d : ℝ) / 8 ≤ (r : ℝ) := by
      have hrCast : (d : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hrNat
      linarith
    have hcSbound : c ≤ cS / 8 := min_le_left _ _
    have hscale : c * β * (d : ℝ) ≤ cS * β * (r : ℝ) := by
      calc
        c * β * (d : ℝ) ≤ (cS / 8) * β * (d : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcSbound hβnonneg)
            (Nat.cast_nonneg _)
        _ = cS * β * ((d : ℝ) / 8) := by ring
        _ ≤ cS * β * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hrReal (mul_nonneg hcS.le hβnonneg)
    have hexp : Real.exp (-cS * β * (r : ℝ)) ≤
        Real.exp (-c * β * (d : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsize : 0 ≤ ((A.card + B.card : ℕ) : ℝ) := Nat.cast_nonneg _
    have hobs : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by positivity
    have hconst : CS * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-cS * β * (r : ℝ)) ≤
        C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-c * β * (d : ℝ)) := by
      calc
        _ ≤ CS * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          have hnonneg : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := hobs
          nlinarith [hCS, hnonneg]
    simpa [W, r, C, c] using le_trans hlarge hconst
  · have hdsmall : d ≤ 3 := by omega
    have hsmall := hbounded β hβB n Θ₁ Θ₂ M hM reference A B f g
      Bf Bg hBf hBg hf hg
    have hcBbound : c ≤ cB / 4 := min_le_right _ _
    have hcd : c * (d : ℝ) ≤ cB := by
      have hdR : (d : ℝ) / 4 ≤ 1 := by
        have hdCast : (d : ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
        linarith
      calc
        c * (d : ℝ) ≤ (cB / 4) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hcBbound (Nat.cast_nonneg _)
        _ = cB * ((d : ℝ) / 4) := by ring
        _ ≤ cB := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hdR hcB.le
    have hexp : Real.exp (-cB * β) ≤ Real.exp (-c * β * (d : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hscale : c * β * (d : ℝ) ≤ cB * β := by
          calc
            c * β * (d : ℝ) = (c * (d : ℝ)) * β := by ring
            _ ≤ cB * β := mul_le_mul_of_nonneg_right hcd hβnonneg
        linarith)
    have hconst : CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-cB * β) ≤
        C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-c * β * (d : ℝ)) := by
      calc
        _ ≤ CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          have hcoeff : CB ≤ CS + CB := by linarith
          have hfactor : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by positivity
          calc
            CB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) ≤
                CB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by
              ring_nf
              exact le_rfl
            _ ≤ (CS + CB) * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff hfactor
            _ = (CS + CB) * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by ring
    simpa [W, C, c] using le_trans hsmall hconst

/- Statement — `matchingSectorFixedReferenceLocalLimit_mixing_all_separations`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimit_mixing_all_separations :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β),
            ∀ (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B,
                ¬ matchingCylinderDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                  β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W)
                (fun s : W → Bool =>
                  f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool =>
                  g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * d)
```

- `d` is the quotient-distance separation threshold between `A` and `B`.
- The `d ≥ 4` case uses the separated local gas at radius `⌊d/4⌋`; the `d < 4` case uses the deterministic reference-spin comparison.
- The resulting constants are uniform in the matching sector and both windows.
-/

end TiltedIsing.Impl.Ising
end
