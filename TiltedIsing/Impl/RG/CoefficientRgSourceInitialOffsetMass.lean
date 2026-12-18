-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialOffsetTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportNorm
import Mathlib.Tactic

/-! # Mass of all source offsets in a running initial child -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Filter Topology
open scoped ENNReal NNReal

/-- The marked initial child's readout on an intrinsic tuple agrees with
its readout in any source window containing the tuple. The field positions,
reflected support, and Fermi data stay fixed (the proof of Lemma 5.32 [`lem:marked-source-comparison`]). -/
private theorem coefficientRgFirstStepSourceField_tupleReadout_eq
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin (k + 1) → JetLeg) (x : Fin (k + 1) → ℤ × ℤ)
    {F : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → F) :
    coefficientRgSourceTupleReadout
        (fun H A => coefficientRgFirstStepSourceField w p (F := H) A (k + 1) α x)
        (fun i => (e i).val) =
      coefficientRgSourceTaylorReadout
        (fun A => coefficientRgFirstStepSourceField w p A (k + 1) α x) e := by
  classical
  let H := coefficientRgSourceTupleSupport (fun i => (e i).val)
  have hHF : H ⊆ F := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (e i).property
  let e₀ (i : Fin n) : H :=
    ⟨(e i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  obtain ⟨P, r, hp⟩ := coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ h p F (k + 1) α x
  change coefficientRgSourceTaylorReadout _ e₀ = _
  refine coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo H F) Metric.isOpen_eball
    (Metric.mem_eball_self hp.r_pos) hp.analyticOnNhd.contDiffOn_of_completeSpace
    (Eventually.of_forall fun A => ?_) e₀ e
    (fun i => coefficientRgSourceExtendTo_single hHF (e₀ i))
  have he := coefficientRgFirstStepSourcePart_eq_of_extension w A
    (coefficientRgSourceExtendTo H F A) (coefficientRgSourceExtendTo_zeroExtension hHF A)
  simp only [Function.comp_apply, coefficientRgFirstStepSourceField, he]

/-- Sum over all positions and edge types of an ordered source tuple at
fixed fermion coordinates. The weighted bound is the multi-index mass
of the same marked initial child. Each finite partial sum is computed
on the union of its supports. The resulting estimate is independent
of that union (the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepSourceField_weightedTaylorMass_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin (k + 1) → JetLeg) (x : Fin (k + 1) → ℤ × ℤ)
    (n : ℕ) (B : CoefficientRgFirstStepPlanarMultiIndex → ℝ≥0∞) :
    let S := Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i))
    let μ (e : Fin n → CoefficientRgEdge) : CoefficientRgFirstStepPlanarMultiIndex :=
      (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp
    (∑' e : Fin n → CoefficientRgEdge, B (μ e) * ENNReal.ofReal
      ‖coefficientRgSourceTupleReadout
        (fun F A => coefficientRgFirstStepSourceField w p (F := F) A (k + 1) α x) e‖) ≤
      ∑' m : {μ : CoefficientRgFirstStepPlanarMultiIndex // μ.toMultiset.toList.length = n},
        B m.val * ENNReal.ofReal ‖w S m.val‖ := by
  classical
  intro S μ
  let G (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F) :=
    coefficientRgFirstStepSourceField w p A (k + 1) α x
  let whole (e : Fin n → CoefficientRgEdge) :=
    B (μ e) * ENNReal.ofReal ‖coefficientRgSourceTupleReadout G e‖
  change (∑' e, whole e) ≤ _
  apply ENNReal.summable.tsum_le_of_sum_le
  intro P
  let F := P.biUnion coefficientRgSourceTupleSupport
  let finite (e : Fin n → F) :=
    B (coefficientRgSourceTupleMultiIndex e) * ENNReal.ofReal ‖coefficientRgSourceTaylorReadout (G F) e‖
  let restrict (e : {e // e ∈ P}) (i : Fin n) : F :=
    ⟨e.val i, Finset.mem_biUnion.mpr ⟨e.val, e.property,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
  have hinj : Function.Injective restrict := fun e f h =>
    Subtype.ext (funext fun i => congrArg (fun g : Fin n → F => (g i).val) h)
  have he (e : {e // e ∈ P}) : finite (restrict e) = whole e.val := by
    have hread := coefficientRgFirstStepSourceField_tupleReadout_eq w a c ρ hρ h
      p k α x (restrict e)
    dsimp only [finite, whole, G]
    rw [← hread]
    rfl
  calc
    _ = ∑ e ∈ P.attach, finite (restrict e) := by
      simp_rw [he]
      exact (Finset.sum_attach P whole).symm
    _ = ∑ e ∈ P.attach.image restrict, finite e := (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ e : Fin n → F, finite e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
    _ ≤ _ := coefficientRgFirstStepSourceField_weightedTaylorSum_le_of_markedNorm
      w a c ρ hρ h p F k α x n B

/-- With a field pinned, the weighted sum over all field positions and
ordered source offsets is bounded by the marked norm of the actual first
integration. The only multiplicity on the right comes from the fermion
lift. The full source tree weight survives (the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepSourceField_rootedOffsetMass_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k n : ℕ) (root : ℤ × ℤ) :
    let W (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
      ENNReal.ofReal (c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)))
    (∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
      if x 0 = root then
        let S := Finset.univ.image (initialEndpoint_originalTuple α x)
        ∑' e : Fin n → CoefficientRgEdge,
          let μ := (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp
          W S μ * ENNReal.ofReal ‖coefficientRgSourceTupleReadout
            (fun F A => coefficientRgFirstStepSourceField w p (F := F) A (k + 1)
              (fun i => (α i, JetMultiIndex.zero)) (-x)) e‖
      else 0) ≤
      (2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
        (4 * firstBulkSourceMarkedNorm w a c ρ) := by
  classical
  intro W
  let M := {μ : FirstBulkSourceMultiIndex // μ.toMultiset.toList.length = n}
  let B (S : Finset FieldOccurrence) := ∑' m : M, W S m * ENNReal.ofReal ‖w S m‖
  have hroot (v : FieldOccurrence) :
      (∑' S : Finset FieldOccurrence, if v ∈ S then B S else 0) ≤
        firstBulkSourceMarkedNorm w a c ρ := by
    unfold firstBulkSourceMarkedNorm
    refine le_trans ?_ (le_iSup _ v)
    apply ENNReal.tsum_le_tsum
    intro S
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]
      have hmem (m : FirstBulkSourceMultiIndex) : v ∈ firstBulkSourceMarkedSupport S m :=
        (mem_firstBulkSourceMarkedSupport v S m).mpr (Or.inl hv)
      simp only [hmem, ite_true]
      calc
        B S = ∑' m : M, ENNReal.ofReal (‖w S m‖ * c.val ^ S.card *
            (ρ : ℝ) ^ firstBulkSourceDegree m *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) := by
          apply tsum_congr
          intro m
          dsimp only [W]
          rw [← ENNReal.ofReal_mul (by positivity [c.property])]
          congr 1
          ring
        _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective
          (f := fun m : M => m.val) Subtype.val_injective
          (fun m => ENNReal.ofReal (‖w S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))))
    · simp [hv]
  calc
    _ ≤ ∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
        if Function.Injective (initialEndpoint_originalTuple α x) ∧ x 0 = root then
          B (Finset.univ.image (initialEndpoint_originalTuple α x)) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro α
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : x 0 = root
      · simp only [hx, and_true, ite_true]
        by_cases hi : Function.Injective (initialEndpoint_originalTuple α x)
        · rw [ite_eq_left hi]
          simpa only [Pi.neg_apply, neg_neg, B] using
            coefficientRgFirstStepSourceField_weightedTaylorMass_le_of_markedNorm
              w a c ρ hρ h p k (fun i => (α i, JetMultiIndex.zero)) (-x) n
              (W (Finset.univ.image (initialEndpoint_originalTuple α x)))
        · rw [ite_eq_right hi]
          have hzero (F : Finset CoefficientRgEdge) :
              (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A
                (k + 1) (fun i => (α i, JetMultiIndex.zero)) (-x)) = fun _ => 0 := by
            funext A
            simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw,
              coefficientRgTorusFirstStepOrderedBulkKernel, Pi.neg_apply, neg_neg, forall_const]
            split
            · rw [initialEndpoint_orderedSupport_repeated _ _ hi, zero_mul]
            · rfl
          simp [coefficientRgSourceTupleReadout, hzero, coefficientRgSourceTaylorReadout]
      · simp [hx]
    _ ≤ (2 : ℝ≥0∞) ^ (k + 1) *
        ∑' u : Fin (k + 1) → FieldOccurrence,
          if Function.Injective u ∧ (u 0).2 = root then B (Finset.univ.image u) else 0 :=
      initialEndpoint_flavor_tsum_le (k + 1)
        (fun u => if Function.Injective u ∧ (u 0).2 = root then B (Finset.univ.image u) else 0)
    _ ≤ (2 : ℝ≥0∞) ^ (k + 1) * ((Nat.factorial (k + 1) : ℝ≥0∞) *
        ∑' S : Finset FieldOccurrence, if S.card = k + 1 then
          ∑' l : Fin 4, if (l, root) ∈ S then B S else 0 else 0) :=
      mul_le_mul' le_rfl (initialEndpoint_positionRoot_tuple_tsum_le k root B)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ∑' S : Finset FieldOccurrence, ∑' l : Fin 4, if (l, root) ∈ S then B S else 0 :=
          ENNReal.tsum_le_tsum (fun S => by split <;> simp)
        _ = ∑' l : Fin 4, ∑' S : Finset FieldOccurrence, if (l, root) ∈ S then B S else 0 :=
          ENNReal.tsum_comm
        _ ≤ _ := by
          rw [tsum_fintype]
          exact (Finset.sum_le_sum fun l _ => hroot (l, root)).trans_eq (by simp)

end TiltedIsing.Impl.RG

end
