-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFourierBand
public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardOneDensity
import TiltedIsing.Impl.RG.RouteBSelectedBareChargeReversal
import Mathlib.Tactic

/-! # Charge reversal for the exterior Fourier read of the C.3 UV seed -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

private theorem fourierTestMap_reverseCharge (L : ℝ) (hL : 0 < L) (N : ℕ)
    {f d : ℕ} (α : Fin f → Bool × Bool)
    (k : Fin f → ReferenceDensityRetainedMode L hL N) (E : Fin f → GeneratorSpace d)
    (ω b : Bool) (x : ℝ × ℝ) :
    referenceUV_fourierTestMap L hL N (fun a => ((α a).1, !(α a).2))
        (fun a => referenceDensityRetainedReversal L hL N (k a)) E
        (referenceUV_positionFieldVector L hL N ω (!b) x) =
      referenceUV_fourierTestMap L hL N α k E
        (referenceUV_positionFieldVector L hL N ω b x) := by
  rw [referenceUV_fourierTestMap_positionFieldVector,
    referenceUV_fourierTestMap_positionFieldVector]
  apply Finset.sum_congr rfl
  intro a _
  have hphase : referenceDensityTorusRawFourierPhase L
      (referenceDensityRetainedReversal L hL N (k a)).val (if !b then x else -x) =
      referenceDensityTorusRawFourierPhase L (k a).val (if b then x else -x) := by
    unfold referenceDensityTorusRawFourierPhase referenceDensityShellMomentum
    change -Complex.I * _ = -Complex.I * _
    simp only [referenceDensityRetainedReversal, referenceDensityPhysicalModeMomentum_reversal,
      Prod.fst_neg, Prod.snd_neg]
    cases b <;> simp <;> ring
  rw [hphase]
  cases h : α a with
  | mk ω' b' => cases b <;> cases b' <;> simp [h]

private theorem bareSelectedLogs_reindexCharge {r m d : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (top : NativeUVC3TopDilation)
    (h : ℤ) (M : ℕ) (χ : Fin m → Bool) (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin m)
    (x : ReferenceUVBarePositions r m)
    (E F : ReferenceUVBarePositions r m → ReferenceUVBareSlot r m → GeneratorSpace d)
    (hp : let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r m)
          let p := e.symm.trans ((routeBBareChargeReversal r m).trans e)
          E x ∘ p.symm = F x) :
    (∑ s : {s // s ∈ referenceUV_bareSelections r m u.card},
      nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x) =
      (-1 : ℂ)^m * ∑ s : {s // s ∈ referenceUV_bareSelections r m u.card},
        nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u F s j x := by
  classical
  let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r m)
  let C := nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x
  let X (P : ReferenceUVBareSlot r m → GeneratorSpace d) :=
    A.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r m) id id +
      (fun i => (0, P i)))
  have hc := routeB_bareSpatialCumulant_reindexChargeProbes L hL top M h χ x (E x)
  change gaussianCovarianceJointCumulant C (X (E x)) =
    (-1 : ℂ)^m • gaussianCovarianceJointCumulant C (X _) at hc
  rw [hp] at hc
  have hcoord := congrArg ((monomialBasis d).coord u) hc
  rw [map_smul, smul_eq_mul] at hcoord
  exact (nativeUVC3TopBareCumulant_coord_eq_selectedLogs L hL v χ top M h u E j x).symm.trans
    (hcoord.trans (congrArg ((-1 : ℂ)^m * ·)
      (nativeUVC3TopBareCumulant_coord_eq_selectedLogs L hL v χ top M h u F j x)))

/-- The actual bare C.3 selected logs, summed over retained subsets,
have one minus sign per marked insertion under reversal of the exterior
field charges and their antiperiodic mode labels. Source labels and all
positions stay fixed. -/
theorem routeB_bareSelectedLogs_reverseFourierCharge {r m d : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (top : NativeUVC3TopDilation) (h : ℤ) (M N : ℕ) (χ : Fin m → Bool)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin m) (x : ReferenceUVBarePositions r m)
    (α : Fin u.card → Bool × Bool)
    (k : Fin u.card → ReferenceDensityRetainedMode L hL N) (E : Fin u.card → GeneratorSpace d) :
    let probe (β : Fin u.card → Bool × Bool) (p : Fin u.card → ReferenceDensityRetainedMode L hL N)
        (y : ReferenceUVBarePositions r m) (i : ReferenceUVBareSlot r m) :=
      let z := (jetKernelOneStepInputEnum (referenceUV_bareDegree r m)).symm i
      referenceUV_fourierTestMap L hL N β p E
        (referenceUV_positionFieldVector L hL N (referenceUV_bareChirality χ z)
          (referenceUV_bareSlotBlack r m i) (y (referenceUV_bareSite z)))
    (∑ s : {s // s ∈ referenceUV_bareSelections r m u.card},
      nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u (probe α k) s j x) =
      (-1 : ℂ)^m * ∑ s : {s // s ∈ referenceUV_bareSelections r m u.card},
        nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u
          (probe (fun a => ((α a).1, !(α a).2))
            (fun a => referenceDensityRetainedReversal L hL N (k a))) s j x := by
  classical
  intro probe
  let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r m)
  let p := e.symm.trans ((routeBBareChargeReversal r m).trans e)
  let β (a : Fin u.card) := ((α a).1, !(α a).2)
  let k' (a : Fin u.card) := referenceDensityRetainedReversal L hL N (k a)
  change (∑ s, nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u (probe α k) s j x) =
    (-1 : ℂ)^m * ∑ s, nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u (probe β k') s j x
  have hp (i : ReferenceUVBareSlot r m) :
      let z := e.symm i
      let w := e.symm (p.symm i)
      referenceUV_bareSite w = referenceUV_bareSite z ∧
      referenceUV_bareChirality χ w = referenceUV_bareChirality χ z ∧
      referenceUV_bareSlotBlack r m (p.symm i) = !(referenceUV_bareSlotBlack r m i) := by
    dsimp only
    have hl := routeB_bareChargeReversal_labels χ (e.symm (p.symm i))
    have he : routeBBareChargeReversal r m (e.symm (p.symm i)) = e.symm i := by
      simp [p]
    dsimp only at hl
    rw [he] at hl
    refine ⟨hl.2.1.symm, hl.2.2.1.symm, ?_⟩
    change decide ((e.symm (p.symm i)).2.val % 2 = 0) = !decide ((e.symm i).2.val % 2 = 0)
    rw [hl.2.2.2]
    have hmod := Nat.mod_lt (e.symm (p.symm i)).2.val (by decide : 0 < 2)
    rcases (show (e.symm (p.symm i)).2.val % 2 = 0 ∨
        (e.symm (p.symm i)).2.val % 2 = 1 by omega) with hh | hh
    all_goals simp [hh]
  have hprobe : probe α k x ∘ p.symm = probe β k' x := by
    funext i
    obtain ⟨hs, hc, hb⟩ := hp i
    change referenceUV_fourierTestMap L hL N α k E
        (referenceUV_positionFieldVector L hL N (referenceUV_bareChirality χ (e.symm (p.symm i)))
          (referenceUV_bareSlotBlack r m (p.symm i)) (x (referenceUV_bareSite (e.symm (p.symm i))))) = _
    rw [hs, hc, hb]
    simpa only [Bool.not_not] using
      (fourierTestMap_reverseCharge L hL N α k E (referenceUV_bareChirality χ (e.symm i))
        (!(referenceUV_bareSlotBlack r m i)) (x (referenceUV_bareSite (e.symm i)))).symm
  exact bareSelectedLogs_reindexCharge L hL v top h M χ u j x (probe α k) (probe β k') hprobe

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
