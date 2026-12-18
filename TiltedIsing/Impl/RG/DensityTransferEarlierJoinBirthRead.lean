-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthFamily
public import TiltedIsing.Impl.Reference.NativeTwoSource
public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
import TiltedIsing.Impl.RG.WardMixedMaskedRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.RG.DensityTransferHistoryRouting

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The birth family reads the centered native mixed step on the next
mask. The two marked input families already include their incoming
divisors, and the birth has the prescribed total translation character. -/
theorem selectedEarlierJoinBirthFamily_masked_hasSum_of_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) {I : (r : ℕ) → Fin (r+2) → Type}
    (words : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
    (q : Fin 2 → ℤ × ℤ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let d := (nativeDivisor D g j)⁻¹
    let birth := earlierJoinBirthFamily D g L j words
    ∀ X Y : Alg (irDim c L), parityMap _ X = X → parityMap _ Y = Y →
    let joint := (nativeReceivingPairStep D g L j Y (X, 0)).2
    let inputs (r : ℕ) : Fin (r+2) → Alg (irDim c L) := Fin.addCases (m := r) (n := 2) (fun _ => V)
      (fun k => if k = 0 then rescaleEven d X else rescaleEven d Y)
    nativeReceivingVacuum D g L j ≠ 0 → scalarPart (substitute V) = 0 →
    Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) n‖) →
    (∀ r k, nativeEarlierJoinFamilyMass (words r k) T κ ρ R < ⊤) →
    nativeEarlierJoinFamilyMass birth.2 T κ ρ (R/2) < ⊤ →
    (∀ r k u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w
      (fun l => q ((earlierJoinBirthSlots r).symm ⟨k,l⟩)) (words r k a))))
      ((basis _).coord u (Q j (inputs r k)))) →
    (∀ u, (¬ ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) → (basis _).coord u joint = 0) →
    ∀ u, HasSum (fun a => (basis _).coord u (Q (j+1) (earlierJoinEval w q (birth.2 a))))
      ((basis _).coord u (Q (j+1) joint)) := by
  classical
  intro D c T R w Q C V d birth X Y hx hy joint inputs hVac hZero hLog hMass hBirth hRows hSupport u
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  let read := (basis (irDim c L)).coord u
  obtain ⟨m, hm, hQ⟩ := coord_receivingProjection c L (j+1) u
  rcases hm with rfl | rfl
  · simp only [Q, hQ, zero_mul]
    exact hasSum_zero
  have hOut Z : read (Q (j+1) Z) = read Z := by
    simpa only [Q, read, one_mul] using hQ Z
  have hIn Z : read (Q j Z) = read Z := by
    calc
      read (Q j Z) = read (Q (j+1) (Q j Z)) := (hOut (Q j Z)).symm
      _ = read (Q (j+1) Z) := congrArg read
        (nativeReceivingLowModeProjection_succ_apply c L (packet7InitialRadius_pos D) j Z)
      _ = read Z := hOut Z
  change HasSum (fun a => read (Q (j+1) (earlierJoinEval w q (birth.2 a)))) (read (Q (j+1) joint))
  simp only [hOut]
  have hCenter Z : read (Z - (Algebra.linearMap ℂ _) (scalarPart Z)) =
      if u = ∅ then 0 else read Z := by
    rw [map_sub, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      ← basis_empty, map_smul, smul_eq_mul]
    change read Z - scalarPart Z * (basis (irDim c L)).coord u (basis _ ∅) = _
    rw [coord_basis]
    by_cases he : u = ∅
    · subst u
      simp [read, scalarPart]
    · simp [he, Ne.symm he]
  have hJoint : read joint = if u = ∅ then 0 else
      read (nativeReceivingMixed D g L j Y (X,0)) := hCenter _
  by_cases hu : u.Nonempty
  · by_cases hConserve : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
        ∏ l, finiteWindowTransferCharacter T z (q l)
    · have hSum := earlierJoin_summable_coord w birth.2 q κ ρ (R/2) hκ hρ (half_pos hR) hBirth u hu
      have hOrders r :
          HasSum (fun p : ∀ k, I r k =>
            ∑ K : NativePositionRetainedSubset (fun k => (words r k (p k)).degree)
                (fun k => (words r k (p k)).colors),
              read (earlierJoinEval w q (birth.2 ⟨r,p,K⟩)))
            (p8Graph c L C r (n := r+1) (inputs r) read) := by
        let F k (a : I r k) := earlierJoinEval w
          (fun l => q ((earlierJoinBirthSlots r).symm ⟨k,l⟩)) (words r k a)
        have ht := WardMerger.wardMaskedCumulant_hasSum_of_slotRows D g L j F (inputs r) read
          hIn (fun k v => (hRows r k v).summable.norm) (hRows r)
        have hp (Z : Alg (irDim c L)) (hZ : parityMap _ Z = Z) :
            parityMap _ (rescaleEven d Z) = rescaleEven d Z :=
          (parityMap_rescaleEven _ Z).trans (congrArg (rescaleEven d) hZ)
        have he : ∀ k, parityMap _ (inputs r k) = inputs r k := by
          intro k
          refine Fin.addCases (m := r) (n := 2) (motive := fun k =>
            parityMap _ (inputs r k) = inputs r k) ?_ ?_ k
          · intro k
            simpa [inputs] using p8Exponent_even D g L j
          · intro k
            fin_cases k <;> simp [inputs, hp X hx, hp Y hy]
        have hScaled := ht.mul_left ((r.factorial : ℂ)⁻¹)
        have hValue := p8Graph_eq c L C r (inputs r) he read
        rw [map_smul, map_smul, smul_eq_mul] at hValue
        rw [hValue] at hScaled
        refine hScaled.congr_fun fun p => ?_
        letI (k : Fin (r+2)) : IsFiniteMeasure (words r k (p k)).measure.variation :=
          earlierJoin_finite_variation w (words r k) κ ρ R hκ hρ hR (hMass r k) (p k)
        have h := selectedEarlierJoinBirthTuple_coord_eq_cumulant P i g j hz hL
          (fun k => (words r k (p k)).even) (fun k => (words r k (p k)).colors)
          (fun k => (words r k (p k)).dirs) (fun k => (words r k (p k)).dirs_length)
          (earlierJoinBirthSlots r) q (fun k => (words r k (p k)).measure) (fun _ => 1)
          u hu hConserve
        have hOne (Z : Alg (irDim c L)) : rescaleEven 1 Z = Z := by
          apply (basis _).ext_elem
          intro v
          change (basis _).coord v (rescaleEven 1 Z) = (basis _).coord v Z
          rw [coord_rescaleEven, one_pow, one_mul]
        have hFintype : nativePositionRetainedSubsetFintype
            (β := fun k => (words r k (p k)).colors) =
            fintype_nativePositionRetainedSubset (fun k => (words r k (p k)).colors) :=
          Subsingleton.elim _ _
        rw [hFintype] at h
        simpa only [birth, earlierJoinBirthFamily, earlierJoinEval, F, read, hOne] using h
      have hNative := p8Terminal_sum_of_vacuumLog D g L j X Y hx hy hVac hZero hLog read
      rw [hJoint, if_neg hu.ne_empty]
      refine hNative.sigma_of_hasSum (fun r => (hOrders r).sigma_of_hasSum
        (fun p => hasSum_fintype (fun K => read (earlierJoinEval w q (birth.2 ⟨r,p,K⟩))))
        (hSum.of_norm.sigma_factor r)) hSum.of_norm
    · rw [show read joint = 0 from hSupport u hConserve]
      have hBad : ∃ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) ≠
          ∏ l, finiteWindowTransferCharacter T z (q l) := not_forall.mp hConserve
      refine hasSum_zero.congr_fun fun a => ?_
      letI : IsFiniteMeasure (birth.2 a).measure.variation :=
        earlierJoin_finite_variation w birth.2 κ ρ (R/2) hκ hρ (half_pos hR) hBirth a
      exact finiteWindowTransferWord_coord_eq_zero_of_nonconserving w (birth.2 a).even
        (birth.2 a).colors (birth.2 a).dirs q (birth.2 a).measure u hBad
  · rw [hJoint, if_pos (Finset.not_nonempty_iff_eq_empty.mp hu)]
    refine hasSum_zero.congr_fun fun a => ?_
    exact finiteWindowTransferWord_coord_eq_zero_of_card_ne w (birth.2 a).colors
      (birth.2 a).dirs q (birth.2 a).measure u (by
        rw [Finset.not_nonempty_iff_eq_empty.mp hu, Finset.card_empty]
        exact (birth.2 a).positive.ne)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
