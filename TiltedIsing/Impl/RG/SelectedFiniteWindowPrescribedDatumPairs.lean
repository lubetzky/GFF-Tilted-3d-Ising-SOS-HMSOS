-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFibreSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedDatumFibre
public import TiltedIsing.Impl.Reference.PlaneBranchSum
import Mathlib.Tactic

/-! # Restricted signed lattice data at the prescribed shell ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The plane term of a retained subset `K` of a tuple of plane blocks: the product of the degree
factors times the output term of the plane rows of `K`, divided by the constants of the plane
identity `planeRows_readout_eq_latticeDatum`; it vanishes unless the retained degree is `m + 2`. -/
@[expose] noncomputable def planeTermAtRatio (D : AdaptedInfraredCutoffData) (ratio : ℂ) (j : ℕ) {r : ℕ}
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) : ℂ :=
  if hdeg : K.degree = m + 2 then
    (∏ v, cc (fb v)) * planeOutputTerm D K.colors
      (planeHistoryRowSumAtRatio D ratio j K.occurrences K.pick root
        (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
        (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
        (noSource r) (.inl ⟨0, K.degree_pos⟩) Ub factor)
      (K.directions dirb) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
    (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
      ((((packet7C3Parameters D).sqrtDisc : ℂ) /
        ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)))
  else 0

variable (Q : ℕ → Prop) [DecidablePred Q] (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ} (cc : ℕ → ℂ)
  {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)

/-- The restricted fibre identity for the lattice terms of a tuple of plane blocks. -/
theorem hasSum_datumTermQ_planeOutput_atRatio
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
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb H.1.val
          H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct Ub).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (colb v))
    (hκ : ∀ (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        if Q Dd.pairs then
          ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
            datumTerm D z j cc colb Ub dirb α u Dd πin
        else 0)
      (∑ K : NativePositionRetainedSubset fb colb,
        if Q K.pairs then planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K else 0) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (r + 1) → ℕ, ∀ v, fb v = d v + 2 :=
    ⟨fun v => fb v - 2, fun v => by have := hfb v; show fb v = fb v - 2 + 2; omega⟩
  obtain rfl : fb = fun v => d v + 2 := funext hd
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hCne : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) colb,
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
  let κ : NativePositionRetainedSubset (fun v => d v + 2) colb → ℂ := fun K =>
    if Q K.pairs then planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K /
      ∏ v, ((d v + 2).factorial : ℂ) else 0
  have hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) colb)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))),
      (if Q (planeLatticeDatum K π' hfe).pairs then
        datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm)
        else 0) = κ K := by
    intro K π'
    rw [planeLatticeDatum_pairs]
    by_cases hQ : Q K.pairs
    · simp only [κ, ite_eq_left hQ]
      by_cases hdeg : K.degree = m + 2
      · have hk := datumTerm_planeLatticeDatum_atRatio D z j cc colb Ub dirb α u hz K π' hfe
          (.inl ⟨0, K.degree_pos⟩) factor root (hint K hdeg) hflav hdeg (hκ K hdeg) hcons
        have hk2 : datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe)
            (fun v => (π' v).symm) * ∏ v, ((d v + 2).factorial : ℂ) =
            planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K := by
          unfold planeTermAtRatio
          rw [dite_eq_left hdeg, eq_div_iff (mul_ne_zero hfactor (hCne K))]
          linear_combination hk
        rw [← hk2]
        field_simp
      · have h0 : datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe)
            (fun v => (π' v).symm) = 0 := by
          unfold datumTerm
          rw [dite_eq_right]
          rw [planeLatticeDatum_external]
          exact hdeg
        have h1 : planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K = 0 := by
          unfold planeTermAtRatio
          rw [dite_eq_right hdeg]
        rw [h0, h1, zero_div]
    · simp only [κ, ite_eq_right hQ]
  have hrange : ∀ x : (Σ Dd : JetKernelOneStepColorDatum (r + 1),
      ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
      x ∉ Set.range (planeFibreMap colb hfe) →
      (if Q x.1.pairs then datumTerm D z j cc colb Ub dirb α u x.1 x.2 else 0) = 0 :=
    fun x hx => by
      rw [datumTerm_eq_zero_of_not_range D z j cc colb Ub dirb α u hfe x hx]
      simp
  have h := hasSum_planeFibre colb hfe
    (fun x => if Q x.1.pairs then datumTerm D z j cc colb Ub dirb α u x.1 x.2 else 0) hrange κ
    (fun K π' => hind K π')
  convert h using 1
  · funext Dd
    by_cases hQ : Q Dd.pairs <;> simp [hQ]
  · refine Finset.sum_congr (by ext; simp) fun K _ => ?_
    by_cases hQ : Q K.pairs
    · simp only [κ, ite_eq_left hQ, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · simp [κ, hQ]

/-- The restricted fibre identity for the norms of the lattice terms. -/
theorem hasSum_datumTermQ_norm_atRatio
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
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb H.1.val
          H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct Ub).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (colb v))
    (hκ : ∀ (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        if Q Dd.pairs then
          ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
            ‖datumTerm D z j cc colb Ub dirb α u Dd πin‖
        else 0)
      (∑ K : NativePositionRetainedSubset fb colb,
        if Q K.pairs then ‖planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K‖ else 0) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (r + 1) → ℕ, ∀ v, fb v = d v + 2 :=
    ⟨fun v => fb v - 2, fun v => by have := hfb v; show fb v = fb v - 2 + 2; omega⟩
  obtain rfl : fb = fun v => d v + 2 := funext hd
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hCne : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) colb,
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
  let κ : NativePositionRetainedSubset (fun v => d v + 2) colb → ℝ := fun K =>
    if Q K.pairs then
      ‖planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K‖ / ‖∏ v, ((d v + 2).factorial : ℂ)‖
    else 0
  have hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) colb)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))),
      (if Q (planeLatticeDatum K π' hfe).pairs then
        ‖datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm)‖
        else 0) = κ K := by
    intro K π'
    rw [planeLatticeDatum_pairs]
    by_cases hQ : Q K.pairs
    · simp only [κ, ite_eq_left hQ]
      by_cases hdeg : K.degree = m + 2
      · have hk := datumTerm_planeLatticeDatum_atRatio D z j cc colb Ub dirb α u hz K π' hfe
          (.inl ⟨0, K.degree_pos⟩) factor root (hint K hdeg) hflav hdeg (hκ K hdeg) hcons
        have hk2 : datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe)
            (fun v => (π' v).symm) * ∏ v, ((d v + 2).factorial : ℂ) =
            planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K := by
          unfold planeTermAtRatio
          rw [dite_eq_left hdeg, eq_div_iff (mul_ne_zero hfactor (hCne K))]
          linear_combination hk
        rw [← hk2, norm_mul]
        field_simp
      · have h0 : datumTerm D z j cc colb Ub dirb α u (planeLatticeDatum K π' hfe)
            (fun v => (π' v).symm) = 0 := by
          unfold datumTerm
          rw [dite_eq_right]
          rw [planeLatticeDatum_external]
          exact hdeg
        have h1 : planeTermAtRatio D (z j) j cc colb Ub dirb α u root factor K = 0 := by
          unfold planeTermAtRatio
          rw [dite_eq_right hdeg]
        rw [h0, h1, norm_zero, zero_div]
    · simp only [κ, ite_eq_right hQ]
  have hrange : ∀ x : (Σ Dd : JetKernelOneStepColorDatum (r + 1),
      ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
      x ∉ Set.range (planeFibreMap colb hfe) →
      (if Q x.1.pairs then ‖datumTerm D z j cc colb Ub dirb α u x.1 x.2‖ else 0) = 0 :=
    fun x hx => by
      rw [datumTerm_eq_zero_of_not_range D z j cc colb Ub dirb α u hfe x hx, norm_zero]
      simp
  have h := hasSum_planeFibre colb hfe
    (fun x => if Q x.1.pairs then ‖datumTerm D z j cc colb Ub dirb α u x.1 x.2‖ else 0) hrange κ
    (fun K π' => hind K π')
  convert h using 1
  · funext Dd
    by_cases hQ : Q Dd.pairs <;> simp [hQ]
  · refine Finset.sum_congr (by ext; simp) fun K _ => ?_
    by_cases hQ : Q K.pairs
    · simp only [κ, ite_eq_left hQ, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hP' : ‖∏ v, ((d v + 2).factorial : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hP
      have hPeq : (∏ v, ((d v + 2).factorial : ℝ)) = ‖∏ v, ((d v + 2).factorial : ℂ)‖ := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun v _ => ?_
        simp
      push_cast
      rw [hPeq]
      field_simp
    · simp [κ, hQ]

end TiltedIsing.Impl.Reference.Packet7R1
