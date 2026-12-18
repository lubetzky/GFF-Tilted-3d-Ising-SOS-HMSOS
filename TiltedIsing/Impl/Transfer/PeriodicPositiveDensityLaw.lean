-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.ProperLiftUnconditional

import Mathlib
import Mathlib.Tactic

/-!
# A stationary ergodic periodic law with all three orientations

The three-phase periodic lozenge tiling below has one third of each orientation. The uniform law
on its three translates is stationary and ergodic for the full diagonal-lattice translation
action, providing a concrete nonempty instance for the positive-density hypotheses.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The phase of an anchor in the three-periodic tiling. -/
def threePhaseValue (r : ZMod 3) (p : HexCoord) : ZMod 3 :=
  (p.1 : ZMod 3) + (p.2 : ZMod 3) + r

/-- Black-triangle orientation for the three-periodic lozenge tiling. -/
def threePhaseBlackOrientation (r : ZMod 3) (p : HexCoord) : Fin 3 :=
  if threePhaseValue r p = 0 then 2 else
    if threePhaseValue r p = 1 then 1 else 0

/-- White-triangle orientation paired with its unique black neighbor. -/
def threePhaseWhiteOrientation (r : ZMod 3) (p : HexCoord) : Fin 3 :=
  if threePhaseValue r p = 0 then 2 else
    if threePhaseValue r p = 1 then 0 else 1

/-- Orientation field of the phase-`r` periodic lozenge matching. -/
def threePhaseOrientation (r : ZMod 3) (v : HexVertex) : Fin 3 :=
  if v.2 then threePhaseBlackOrientation r v.1 else threePhaseWhiteOrientation r v.1

theorem zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

@[simp] private theorem zmod_three_zero_ne_one : (0 : ZMod 3) ≠ 1 := by decide
@[simp] private theorem zmod_three_zero_ne_two : (0 : ZMod 3) ≠ 2 := by decide
@[simp] private theorem zmod_three_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide
@[simp] private theorem zmod_three_one_ne_two : (1 : ZMod 3) ≠ 2 := by decide
@[simp] private theorem zmod_three_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
@[simp] private theorem zmod_three_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide

theorem threePhaseValue_east (r : ZMod 3) (p : HexCoord) :
    threePhaseValue r (p + (1, 0)) = threePhaseValue r p + 1 := by
  simp [threePhaseValue]
  ring

theorem threePhaseValue_south (r : ZMod 3) (p : HexCoord) :
    threePhaseValue r (p - (0, 1)) = threePhaseValue r p - 1 := by
  simp [threePhaseValue]
  ring

theorem threePhaseValue_north (r : ZMod 3) (p : HexCoord) :
    threePhaseValue r (p + (0, 1)) = threePhaseValue r p + 1 := by
  simp [threePhaseValue]
  ring

theorem threePhaseValue_west (r : ZMod 3) (p : HexCoord) :
    threePhaseValue r (p - (1, 0)) = threePhaseValue r p - 1 := by
  simp [threePhaseValue]
  ring

theorem threePhaseMatching_property (r : ZMod 3) (v : HexVertex) :
    threePhaseOrientation r (lozengeNeighbor v (threePhaseOrientation r v)) =
      threePhaseOrientation r v := by
  rcases v with ⟨p, color⟩
  cases color
  · have hs := zmod_three_cases (threePhaseValue r p)
    rcases hs with hs | hs | hs
    · simp [threePhaseOrientation, threePhaseBlackOrientation,
        threePhaseWhiteOrientation, lozengeNeighbor, honeycombWhiteNeighborCoord,
        blackVertex, whiteVertex, hs]
    · have ht : threePhaseValue r (p + (0, 1)) = 2 := by
        rw [threePhaseValue_north, hs]
        norm_num
      simp [threePhaseOrientation, threePhaseBlackOrientation,
        threePhaseWhiteOrientation, lozengeNeighbor, honeycombWhiteNeighborCoord,
        blackVertex, whiteVertex, hs, ht] <;> norm_num
    · have ht : threePhaseValue r (p - (1, 0)) = 1 := by
        rw [threePhaseValue_west, hs]
        norm_num
      simp [threePhaseOrientation, threePhaseBlackOrientation,
        threePhaseWhiteOrientation, lozengeNeighbor, honeycombWhiteNeighborCoord,
        blackVertex, whiteVertex, hs, ht] <;> norm_num
  · have hs := zmod_three_cases (threePhaseValue r p)
    rcases hs with hs | hs | hs
    · simp [threePhaseOrientation, threePhaseBlackOrientation,
        threePhaseWhiteOrientation, lozengeNeighbor, honeycombNeighborCoord,
        blackVertex, whiteVertex, hs]
    · have ht : threePhaseValue r (p + (1, 0)) = 2 := by
        rw [threePhaseValue_east, hs]
        norm_num
      simp [threePhaseOrientation, threePhaseBlackOrientation,
        threePhaseWhiteOrientation, lozengeNeighbor, honeycombNeighborCoord,
        blackVertex, whiteVertex, hs, ht] <;> norm_num
    · have ht : threePhaseValue r (p - (0, 1)) = 1 := by
        rw [threePhaseValue_south, hs]
        norm_num
      simp [threePhaseOrientation, threePhaseBlackOrientation,
        threePhaseWhiteOrientation, lozengeNeighbor, honeycombNeighborCoord,
        blackVertex, whiteVertex, hs, ht] <;> norm_num

theorem quotientHex_bot_injective :
    Function.Injective (quotientHex (⊥ : AddSubgroup HexCoord)) := by
  intro v w h
  have h' : v.1 - w.1 ∈ (⊥ : AddSubgroup HexCoord) ∧ v.2 = w.2 := by
    simpa only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem] using h
  have hcoord : v.1 = w.1 := sub_eq_zero.mp h'.1
  have hcolor : v.2 = w.2 := h'.2
  exact Prod.ext hcoord hcolor

/-- One phase of the explicit three-periodic plane lozenge tiling. -/
def threePhaseMatching (r : ZMod 3) : Dimers.PlaneHoneycombMatching :=
  ⟨threePhaseOrientation r, by
    constructor
    · intro v w hvw
      have heq : v = w := quotientHex_bot_injective hvw
      simpa [heq]
    · exact threePhaseMatching_property r⟩

/-- Translating a phase matching adds the lattice displacement to its phase. -/
theorem threePhaseMatching_translate (r : ZMod 3) (k : HexCoord) :
    translatePlaneMatching (-k) (threePhaseMatching r) =
      threePhaseMatching (r + (k.1 : ZMod 3) + (k.2 : ZMod 3)) := by
  apply Subtype.ext
  funext v
  rcases v with ⟨p, color⟩
  cases color <;>
    simp [translatePlaneMatching, threePhaseMatching, threePhaseOrientation,
      threePhaseBlackOrientation, threePhaseWhiteOrientation, threePhaseValue,
      translateHex, add_assoc, add_comm, add_left_comm] <;> ring

/-- Two independent lattice translations preserve every phase, so the matching is doubly
periodic. -/
theorem threePhaseMatching_twoPeriods (r : ZMod 3) :
    translatePlaneMatching (-((1, -1) : HexCoord)) (threePhaseMatching r) =
        threePhaseMatching r ∧
      translatePlaneMatching (-((3, 0) : HexCoord)) (threePhaseMatching r) =
        threePhaseMatching r := by
  constructor
  · rw [threePhaseMatching_translate]
    have h : ((1 : ℤ) : ZMod 3) + ((-1 : ℤ) : ZMod 3) = 0 := by norm_num
    simp [h]
  · rw [threePhaseMatching_translate]
    have h : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    simp [Int.cast_ofNat, h]

/-- Equal weight on the three residues modulo three. -/
noncomputable def threePhaseUniformPMF : PMF (ZMod 3) :=
  PMF.ofFintype (fun _ : ZMod 3 => (1 / 3 : ENNReal)) (by
    classical
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [ENNReal.div_eq_inv_mul, mul_one]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem threePhaseUniformPMF_apply (r : ZMod 3) :
    threePhaseUniformPMF r = (1 / 3 : ENNReal) := by
  simp [threePhaseUniformPMF]

theorem threePhaseUniform_add (c : ZMod 3) :
    threePhaseUniformPMF.map (fun r => r + c) = threePhaseUniformPMF := by
  classical
  ext r
  rw [PMF.map_apply]
  have hx : r = (r - c) + c := by abel
  rw [tsum_eq_single (r - c)]
  · rw [if_pos hx, threePhaseUniformPMF_apply, threePhaseUniformPMF_apply]
  · intro a ha
    have hne : r ≠ a + c := by
      intro h
      apply ha
      calc
        a = a + c - c := by abel
        _ = r - c := by rw [h]
    simp [hne]

/-- The uniform law on the three periodic phases, as a measure on plane matchings. -/
noncomputable def threePhaseMeasure : Measure Dimers.PlaneHoneycombMatching :=
  (threePhaseUniformPMF.map threePhaseMatching).toMeasure

theorem threePhaseMeasure_isProbability : IsProbabilityMeasure threePhaseMeasure := by
  change IsProbabilityMeasure ((threePhaseUniformPMF.map threePhaseMatching).toMeasure)
  infer_instance

theorem measurable_translatePlaneMatching (k : HexCoord) :
    Measurable (fun M : Dimers.PlaneHoneycombMatching => translatePlaneMatching k M) := by
  have hpi : Measurable (fun M : Dimers.PlaneHoneycombMatching =>
      fun v : HexVertex => M.val (translateHex (-k) v)) :=
    measurable_pi_iff.mpr fun v =>
      (measurable_pi_apply (translateHex (-k) v)).comp measurable_subtype_coe
  unfold translatePlaneMatching
  exact hpi.subtype_mk

theorem threePhaseMeasure_map_translate (k : HexCoord) :
    threePhaseMeasure.map (fun M => translatePlaneMatching (-k) M) = threePhaseMeasure := by
  let c : ZMod 3 := (k.1 : ZMod 3) + (k.2 : ZMod 3)
  have hphase : (fun r : ZMod 3 => translatePlaneMatching (-k) (threePhaseMatching r)) =
      fun r => threePhaseMatching (r + c) := by
    funext r
    simpa [c, add_assoc] using threePhaseMatching_translate r k
  have hpmf :
      (threePhaseUniformPMF.map threePhaseMatching).map
          (fun M => translatePlaneMatching (-k) M) =
        threePhaseUniformPMF.map threePhaseMatching := by
    calc
      (threePhaseUniformPMF.map threePhaseMatching).map
          (fun M => translatePlaneMatching (-k) M) =
          threePhaseUniformPMF.map
            ((fun M => translatePlaneMatching (-k) M) ∘ threePhaseMatching) :=
        PMF.map_comp _ _ _
      _ = threePhaseUniformPMF.map
          (threePhaseMatching ∘ fun r => r + c) := by
        exact congrArg (fun f : ZMod 3 → Dimers.PlaneHoneycombMatching =>
          threePhaseUniformPMF.map f) hphase
      _ = (threePhaseUniformPMF.map (fun r => r + c)).map threePhaseMatching :=
        (PMF.map_comp _ _ _).symm
      _ = threePhaseUniformPMF.map threePhaseMatching := by
        rw [threePhaseUniform_add c]
  calc
    threePhaseMeasure.map (fun M => translatePlaneMatching (-k) M) =
        (((threePhaseUniformPMF.map threePhaseMatching).map
          (fun M => translatePlaneMatching (-k) M)).toMeasure) :=
            PMF.toMeasure_map
              (p := threePhaseUniformPMF.map threePhaseMatching)
              (f := fun M => translatePlaneMatching (-k) M)
              (measurable_translatePlaneMatching (-k))
    _ = threePhaseMeasure := by rw [hpmf]; rfl

/-- Measure of a matching event is the uniform phase probability of its inverse image. -/
theorem threePhaseMeasure_apply (A : Set Dimers.PlaneHoneycombMatching)
    (hA : MeasurableSet A) :
    threePhaseMeasure A =
      threePhaseUniformPMF.toMeasure (threePhaseMatching ⁻¹' A) := by
  exact PMF.toMeasure_map_apply threePhaseMatching (threePhaseUniformPMF) A
    (measurable_of_finite threePhaseMatching) hA

theorem threePhase_orientation_exists (i : Fin 3) :
    ∃ r : ZMod 3, (threePhaseMatching r).val (blackVertex (0, 0)) = i := by
  fin_cases i
  · refine ⟨2, ?_⟩
    norm_num [threePhaseMatching, threePhaseOrientation,
      threePhaseBlackOrientation, threePhaseValue, blackVertex]
  · refine ⟨1, ?_⟩
    norm_num [threePhaseMatching, threePhaseOrientation,
      threePhaseBlackOrientation, threePhaseValue, blackVertex]
  · refine ⟨0, ?_⟩
    norm_num [threePhaseMatching, threePhaseOrientation,
      threePhaseBlackOrientation, threePhaseValue, blackVertex]

/-- The phase labels are distinct because the black triangle at the origin sees all three
orientations. -/
theorem threePhaseMatching_injective : Function.Injective threePhaseMatching := by
  let originOrientation : ZMod 3 → Fin 3 :=
    fun r => (threePhaseMatching r).val (blackVertex (0, 0))
  have hsurj : Function.Surjective originOrientation := by
    intro i
    exact threePhase_orientation_exists i
  have hbij : Function.Bijective originOrientation :=
    (Fintype.bijective_iff_surjective_and_card originOrientation).2
      ⟨hsurj, by simp⟩
  intro r s hrs
  apply hbij.1
  exact congrArg (fun M : Dimers.PlaneHoneycombMatching =>
    M.val (blackVertex (0, 0))) hrs

/-- The uniform three-phase law is stationary, ergodic, and has positive density for every
orientation. -/
noncomputable def threePhaseStationaryErgodicLaw : StationaryErgodicLozengeLaw := by
  classical
  letI : IsProbabilityMeasure threePhaseMeasure := threePhaseMeasure_isProbability
  refine ⟨threePhaseMeasure, ?_, ?_, ?_, ?_, ?_⟩
  · exact threePhaseMeasure_isProbability
  · intro k g hg
    let T : Dimers.PlaneHoneycombMatching → Dimers.PlaneHoneycombMatching :=
      fun M => translatePlaneMatching (-k) M
    have hmap := threePhaseMeasure_map_translate k
    have hgaes : AEStronglyMeasurable g (threePhaseMeasure.map T) := by
      rw [hmap]
      exact hg.aestronglyMeasurable
    calc
      (∫ M, g (T M) ∂threePhaseMeasure) =
          ∫ M, g M ∂threePhaseMeasure.map T :=
        (integral_map (measurable_translatePlaneMatching (-k)).aemeasurable hgaes).symm
      _ = ∫ M, g M ∂threePhaseMeasure := by rw [hmap]
  · intro k A hA
    have hmap := threePhaseMeasure_map_translate k
    rw [← Measure.map_apply (measurable_translatePlaneMatching (-k)) hA, hmap]
  · intro A hA hinv
    let T : Dimers.PlaneHoneycombMatching → Dimers.PlaneHoneycombMatching :=
      fun M => translatePlaneMatching (-((1, 0) : HexCoord)) M
    have hstepSet : T ⁻¹' A = A := by
      simpa [T] using hinv (1, 0)
    have hstep (r : ZMod 3) :
        threePhaseMatching (r + 1) ∈ A ↔ threePhaseMatching r ∈ A := by
      have h := Set.ext_iff.mp hstepSet (threePhaseMatching r)
      have htrans : T (threePhaseMatching r) = threePhaseMatching (r + 1) := by
        dsimp [T]
        simpa using threePhaseMatching_translate r (1, 0)
      change T (threePhaseMatching r) ∈ A ↔ threePhaseMatching r ∈ A at h
      rw [htrans] at h
      exact h
    have hsame (r : ZMod 3) :
        threePhaseMatching r ∈ A ↔ threePhaseMatching 0 ∈ A := by
      have hc := zmod_three_cases r
      rcases hc with hr | hr | hr
      · simpa [hr]
      · rw [hr]
        simpa using hstep 0
      · rw [hr]
        have h1 := hstep 1
        have h0 := hstep 0
        have h12 : (1 : ZMod 3) + 1 = 2 := by norm_num
        simpa [h12] using h1.trans h0
    by_cases h0 : threePhaseMatching 0 ∈ A
    · right
      have hpre : threePhaseMatching ⁻¹' Aᶜ = ∅ := by
        ext r
        simp [hsame r, h0]
      have hAcompl : MeasurableSet Aᶜ := hA.compl
      rw [threePhaseMeasure_apply Aᶜ hAcompl, hpre]
      simp
    · left
      have hpre : threePhaseMatching ⁻¹' A = ∅ := by
        ext r
        simp [hsame r, h0]
      rw [threePhaseMeasure_apply A hA, hpre]
      simp
  · intro i
    obtain ⟨r, hr⟩ := threePhase_orientation_exists i
    let A : Set Dimers.PlaneHoneycombMatching :=
      {M | M.val (blackVertex (0, 0)) = i}
    have hA : MeasurableSet A := orientation_event_measurable (blackVertex (0, 0)) i
    have hsubset : ({r} : Set (ZMod 3)) ⊆ threePhaseMatching ⁻¹' A := by
      intro s hs
      have : s = r := Set.mem_singleton_iff.mp hs
      subst s
      exact hr
    have hmass : 0 < threePhaseUniformPMF.toMeasure ({r} : Set (ZMod 3)) := by
      rw [PMF.toMeasure_apply_singleton threePhaseUniformPMF r
        (measurableSet_singleton r)]
      simp [threePhaseUniformPMF]
    have hphasepos : 0 < threePhaseUniformPMF.toMeasure (threePhaseMatching ⁻¹' A) :=
      lt_of_lt_of_le hmass (measure_mono hsubset)
    have hmassA : 0 < threePhaseMeasure A := by
      rw [threePhaseMeasure_apply A hA]
      exact hphasepos
    have hfinite : threePhaseMeasure A < ⊤ := measure_lt_top _ _
    exact ENNReal.toReal_pos hmassA.ne' hfinite.ne

/-- Applying the unconditional proper-lift theorem to the explicit positive-density periodic law.
The finite orbit therefore has positive probability of satisfying all proper-lift conclusions. -/
theorem threePhaseLaw_positive_density_proper_lift :
    ∀ᵐ M ∂threePhaseStationaryErgodicLaw.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity threePhaseStationaryErgodicLaw 0)
        (lozengeOrientationDensity threePhaseStationaryErgodicLaw 1) ∧
        ((∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
          (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
            fiber i (matchingSurface M) c z = decide (z < h)) ∧
          IsGraphConfiguration (matchingSurface M) ∧
          (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
            |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
              K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
            ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
              max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
                |physicalReferencePlaneDeviation
                  (lozengeOrientationDensity threePhaseStationaryErgodicLaw)
                  (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)) ∧
        (∃ hgraphM : IsGraphConfiguration (matchingSurface M),
          ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
            M.val (blackVertex root) = 2 →
              ∃ W : Finset HexCoord,
                root ∈ W ∧
                (∀ z ∈ F,
                  Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
                (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                  (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
                (∀ N : Dimers.PlaneHoneycombMatching,
                  liftedDiagonalPatchAgreement M N W →
                    ∀ z ∈ F,
                      TiltedIsing.columnHeight (matchingSurface N) z =
                        TiltedIsing.columnHeight (matchingSurface M) z)) := by
  exact positive_density_proper_lift_unconditional threePhaseStationaryErgodicLaw

/-! ### Statement

```lean
theorem threePhaseLaw_positive_density_proper_lift :
    ∀ᵐ M ∂threePhaseStationaryErgodicLaw.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity threePhaseStationaryErgodicLaw 0)
        (lozengeOrientationDensity threePhaseStationaryErgodicLaw 1) ∧
        ((∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
          (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
            fiber i (matchingSurface M) c z = decide (z < h)) ∧
          IsGraphConfiguration (matchingSurface M) ∧
          (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
            |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
              K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
            ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
              max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
                |physicalReferencePlaneDeviation
                  (lozengeOrientationDensity threePhaseStationaryErgodicLaw)
                  (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)) ∧
        (∃ hgraphM : IsGraphConfiguration (matchingSurface M),
          ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
            M.val (blackVertex root) = 2 →
              ∃ W : Finset HexCoord,
                root ∈ W ∧
                (∀ z ∈ F,
                  Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
                (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                  (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
                (∀ N : Dimers.PlaneHoneycombMatching,
                  liftedDiagonalPatchAgreement M N W →
                    ∀ z ∈ F,
                      TiltedIsing.columnHeight (matchingSurface N) z =
                        TiltedIsing.columnHeight (matchingSurface M) z))
```

- The source law's stationary ergodic and positive-density hypotheses are witnessed by
  `threePhaseStationaryErgodicLaw` and its three orientation-density proofs.
- The almost-sure quantifier is the leading `∀ᵐ M ∂threePhaseStationaryErgodicLaw.measure`.
- The conclusion is the sublinear lift, fiber ends and unique transitions, graph and height
  bounds, reference-plane estimate, and finite-patch determination displayed above.
- Source dependence: the three-phase law construction plus the unconditional proper-lift theorem;
  this is a nonvacuity witness, not a new source node.
-/

end TiltedIsing.Impl.Transfer

end
