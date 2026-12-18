-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedDatumLattice
public import TiltedIsing.Impl.Reference.PlaneFibreSum
import Mathlib.Tactic

/-! # Sum over lattice data at the prescribed shell ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ} {d : Fin (r + 1) → ℕ}
  (cc : ℕ → ℂ) (β : ∀ v, Fin (d v + 2) → Bool × Bool)
  (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (dirs : ∀ v, Fin (d v + 2) → List (Fin 2)) {m : ℕ}
  (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)

theorem datumTerm_planeLatticeDatum_atRatio
    (hz : ‖z j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    [∀ v, IsFiniteMeasure (U v).variation]
    (anchor : Fin K.degree ⊕ Fin 0) (factor : ℂ) (root : Fin (r + 1))
    (hint : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex
        K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D (z j) j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (β v)) (hdeg : K.degree = m + 2)
    (hκ : ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
      (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    datumTerm D z j cc β U dirs α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm) *
        (factor * ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
            K.pairs)) * ∏ v, ((d v + 2).factorial : ℂ))) =
      (∏ v, cc (d v + 2)) * planeOutputTerm D K.colors
        (planeHistoryRowSumAtRatio D (z j) j K.occurrences K.pick root
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          (noSource r) anchor U factor)
        (K.directions dirs) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) := by
  have hexp := planeLatticeDatum_external K π' hfe
  have hext : (planeLatticeDatum K π' hfe).external = m + 2 := hexp.trans hdeg
  have hcons' : ∑ i, infraredPhysicalMomenta D.shell.p (fun x => α (Fin.cast hdeg x))
      (fun x => u (Fin.cast hdeg x)) i = 0 := by
    rw [← hcons]
    exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun i => rfl)
  have halt := planeOutputTerm_eq_latticeAlternated_atRatio D z j hz K π' hfe U dirs anchor factor
    root hint hflav (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) hκ hcons'
  unfold datumTerm
  rw [dite_eq_left hext]
  have hblk := fun (π : Equiv.Perm (Fin (planeLatticeDatum K π' hfe).external)) =>
    latticeRoutedSumT_block_eq D z j β U dirs hfe K π'
      (fun k => α (finCongr hext (π k))) (fun k => u (finCongr hext (π k)))
  simp only [hblk]
  have hSP : ∑ π : Equiv.Perm (Fin (planeLatticeDatum K π' hfe).external),
      (Equiv.Perm.sign π : ℂ) *
        latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
          (planeLatticeDatum K π' hfe).family
          (fun k => α (finCongr hext (π k))) (fun k => u (finCongr hext (π k)))
          d (planeLatticeDatum_length K π' hfe)
          (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
            planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
              (fun x : Fin (d v + 2) => β' ((π' v).symm x))
              (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
          (fun _ _ => True) =
      ∑ π : Equiv.Perm (Fin K.degree), (Equiv.Perm.sign π : ℂ) *
        latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
          (planeLatticeDatum K π' hfe).family
          (fun i => α (Fin.cast hdeg (π (finCongr hexp i))))
          (fun i => u (Fin.cast hdeg (π (finCongr hexp i))))
          d (planeLatticeDatum_length K π' hfe)
          (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
            planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
              (fun x : Fin (d v + 2) => β' ((π' v).symm x))
              (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
          (fun _ _ => True) := by
    refine sum_perm_finCongr hexp _ _ fun π => ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 2
  have hN : ((planeLatticeDatum K π' hfe).external.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : (∏ v, ((d v + 2).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdN : jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family =
      ((planeLatticeDatum K π' hfe).external.factorial : ℂ) / ∏ v, ((d v + 2).factorial : ℂ) := by
    unfold jetKernelOneStepDatumNormalization
    congr 1
    exact Finset.prod_congr rfl fun v _ => by rw [planeLatticeDatum_length]
  have hs : (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ) =
      ∏ v, (Equiv.Perm.sign (π' v) : ℂ) := by
    simp [Units.coe_prod]
  rw [hdN, hs, ← hSP] at halt
  exact fibre_algebra _ _ _ _ _ _ _ _ _ _ hN hP halt

theorem hasSum_datumTerm_planeOutput_atRatio
    (hz : ‖z j‖ ≤ 1 / 2)
    (hfe : ∀ v, Even (d v + 2)) [∀ v, IsFiniteMeasure (U v).variation]
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) β, K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D (z j) j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (β v))
    (hκ : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) β) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))), datumTerm D z j cc β U dirs α u Dd πin)
      (∑ K : NativePositionRetainedSubset (fun v => d v + 2) β,
        if hdeg : K.degree = m + 2 then
          (∏ v, cc (d v + 2)) * planeOutputTerm D K.colors
            (planeHistoryRowSumAtRatio D (z j) j K.occurrences K.pick root
              (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
              (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
              (noSource r) (.inl ⟨0, K.degree_pos⟩) U factor)
            (K.directions dirs) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
          (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)))
        else 0) := by
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hCne : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) β,
      ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
          K.pairs) ≠ 0 := by
    intro K
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (div_ne_zero ?_ ?_))
    · exact_mod_cast (pow_pos hs 2).ne'
    · exact_mod_cast hsq
    · exact_mod_cast hs.ne'
  have hP : (∏ v, ((d v + 2).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let κ : NativePositionRetainedSubset (fun v => d v + 2) β → ℂ := fun K =>
    if hdeg : K.degree = m + 2 then
      (∏ v, cc (d v + 2)) * planeOutputTerm D K.colors
        (planeHistoryRowSumAtRatio D (z j) j K.occurrences K.pick root
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          (noSource r) (.inl ⟨0, K.degree_pos⟩) U factor)
        (K.directions dirs) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
      (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
          K.pairs)) * ∏ v, ((d v + 2).factorial : ℂ))
    else 0
  have hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) β)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))),
      datumTerm D z j cc β U dirs α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm) =
        κ K := by
    intro K π'
    by_cases hdeg : K.degree = m + 2
    · simp only [κ, dif_pos hdeg]
      have hk := datumTerm_planeLatticeDatum_atRatio D z j cc β U dirs α u hz K π' hfe
        (.inl ⟨0, K.degree_pos⟩) factor root (hint K hdeg) hflav hdeg (hκ K hdeg) hcons
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hfactor (hCne K)) hP)]
      linear_combination hk
    · simp only [κ, dif_neg hdeg]
      unfold datumTerm
      rw [dite_eq_right]
      rw [planeLatticeDatum_external]
      exact hdeg
  have h := hasSum_datumTerm_of_planeFibre D z j cc β U dirs α u hfe κ hind
  convert h using 1
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hdeg : K.degree = m + 2
  · simp only [κ, dif_pos hdeg]
    field_simp [hfactor, hCne K, hP]
  · simp only [κ, dif_neg hdeg, mul_zero]

/-- The same for blocks of arbitrary degrees `fb v ≥ 2`. -/
theorem hasSum_datumTerm_planeOutput_gen_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ} (cc : ℕ → ℂ) {m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (hz : ‖z j‖ ≤ 1 / 2)
    {fb : Fin (r + 1) → ℕ} (hfb : ∀ v, 2 ≤ fb v) (hfe : ∀ v, Even (fb v))
    (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (Ub v).variation] (dirb : ∀ v, Fin (fb v) → List (Fin 2))
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ K : NativePositionRetainedSubset fb colb, K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks fb (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D (z j) j K.occurrences K.pick
          (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct Ub).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (colb v))
    (hκ : ∀ (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))), datumTerm D z j cc colb Ub dirb α u Dd πin)
      (∑ K : NativePositionRetainedSubset fb colb,
        if hdeg : K.degree = m + 2 then
          (∏ v, cc (fb v)) * planeOutputTerm D K.colors
            (planeHistoryRowSumAtRatio D (z j) j K.occurrences K.pick root
              (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
              (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
              (noSource r) (.inl ⟨0, K.degree_pos⟩) Ub factor)
            (K.directions dirb) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
          (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)))
        else 0) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (r + 1) → ℕ, ∀ v, fb v = d v + 2 :=
    ⟨fun v => fb v - 2, fun v => by have := hfb v; show fb v = fb v - 2 + 2; omega⟩
  obtain rfl : fb = fun v => d v + 2 := funext hd
  exact hasSum_datumTerm_planeOutput_atRatio D z j cc colb Ub dirb α u hz hfe root factor hfactor
    hint hflav hκ hcons

end TiltedIsing.Impl.Reference.Packet7R1
