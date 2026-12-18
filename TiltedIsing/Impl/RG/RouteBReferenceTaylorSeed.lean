-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedRun
import all TiltedIsing.Impl.RG.RouteBSourceScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Taylor normalization of the sampled Route B source seed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Give Item 5 the source Taylor coefficient of each sampled input.
The field factorial and all the prescribed shell data are retained. -/
@[expose] noncomputable def routeBTaylorSeed {D : KernelChart}
    (X : Item5PrescribedExpansion D) : Item5PrescribedExpansion D :=
  { X with initial := fun e n a x =>
      ((e.1 :: e.2).length.factorial : ℂ)⁻¹ * X.initial e n a x }

/-- Polarizing the corrected seed recovers the sampled labelled source coefficient. -/
theorem routeBTaylorSeed_initial {D : KernelChart} (X : Item5PrescribedExpansion D)
    (w : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ((w.1 :: w.2).length.factorial : ℂ) * (routeBTaylorSeed X).initial w n a x =
      X.initial w n a x := by
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) _

private theorem routeB_allocate_polarize_of_mul {t : ℕ} (e : SourceWord)
    (U : SourceWord → Raw) (R : (Fin t → Raw) → ℂ)
    (h : ∀ (K : Fin t → Raw) (z : Fin t → ℂ),
      R (fun i => routeBRawMul (z i) (K i)) = (∏ i, z i) * R K) :
    (e.length.factorial : ℂ) * allocate e U R =
      ∑ f : Fin e.length → Fin t, R (fun i n a x =>
        ((subword e f i).length.factorial : ℂ) * U (subword e f i) n a x) := by
  unfold allocate
  have hn : (e.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact Finset.sum_congr rfl fun f _ =>
    (h (fun i => U (subword e f i)) (fun i => ((subword e f i).length.factorial : ℂ))).symm

variable {p : Fin 2 → ℝ × ℝ} {t : ℕ} (g : JetKernelOneStepPairingData p)
  (e : SourceWord) (U : SourceWord → Raw)

/-- For each labelled allocation, restoring the output factorial gives
the contraction of the polarized children in the scalar sector. -/
theorem routeB_allocate_vacuum (d : SourceRGVacuumColorDatum t) :
    (e.length.factorial : ℂ) * allocate e U (sourceRGVacuumContraction g t d) =
      ∑ f : Fin e.length → Fin t, sourceRGVacuumContraction g t d (fun i n a x =>
        ((subword e f i).length.factorial : ℂ) * U (subword e f i) n a x) :=
  routeB_allocate_polarize_of_mul e U _ fun K z =>
    routeB_alternatingContraction_mul _ _ _ K z _ _

/-- The same allocation identity holds before the exterior field readout. -/
theorem routeB_allocate_field (d : JetKernelOneStepColorDatum t)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (e.length.factorial : ℂ) * allocate e U
      (fun K => sourceRGRawColorContraction g t d K n a x) =
      ∑ f : Fin e.length → Fin t, sourceRGRawColorContraction g t d (fun i k b y =>
        ((subword e f i).length.factorial : ℂ) * U (subword e f i) k b y) n a x :=
  routeB_allocate_polarize_of_mul e U _ fun K z => routeB_colorContraction_mul g d K z n a x

/-- The source Taylor normalization commutes with the alternating
projection and preserves balance. -/
theorem routeBTaylorSeed_initial_law {D : KernelChart} (X : Item5PrescribedExpansion D)
    (h : SourceLaw X.initial) : SourceLaw (routeBTaylorSeed X).initial := by
  intro e n a x
  obtain ⟨hperm, hsupport⟩ := h e n a x
  refine ⟨fun π => ?_, fun hb => ?_⟩
  · simp only [routeBTaylorSeed, hperm π, mul_left_comm]
  · simp only [routeBTaylorSeed, hsupport hb, mul_zero]

/-- Polarizing the shell-zero prepared coefficient of the Taylor seed
recovers the prepared labelled Fourier row, including at two sources. -/
theorem routeBTaylorSeed_sourcePrepared_zero {D : KernelChart}
    (X : Item5PrescribedExpansion D) (hz : (X.history 0).2 = 0)
    (e : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ((e.1 :: e.2).length.factorial : ℂ) *
      (routeBTaylorSeed X).toPrimitive.sourcePrepared 0 (e.1 :: e.2) n a x =
        X.toPrimitive.sourcePrepared 0 (e.1 :: e.2) n a x := by
  rw [(routeBTaylorSeed X).toPrimitive.sourcePrepared_zero_eq_endpoint hz,
    X.toPrimitive.sourcePrepared_zero_eq_endpoint hz]
  exact routeBTaylorSeed_initial X e n a x

private theorem routeBTaylorSeed_ordinaryPrefix {D : KernelChart}
    (X : Item5PrescribedExpansion D) (j : ℕ) :
    (routeBTaylorSeed X).toPrimitive.ordinaryPrefix j = X.toPrimitive.ordinaryPrefix j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Item5PrimitivePrefix.ordinaryPrefix, ih]
    rfl

private theorem routeBTaylorSeed_orderedField_singleton {D : KernelChart}
    (X : Item5PrescribedExpansion D) (j : ℕ) (e : CoefficientRgEdge)
    (h : (routeBTaylorSeed X).toPrimitive.sourcePrefix j (e, []) =
      X.toPrimitive.sourcePrefix j (e, [])) :
    orderedField ((routeBTaylorSeed X).toPrimitive.paired j)
      ((routeBTaylorSeed X).toPrimitive.sourcePrepared j) [e] =
    orderedField (X.toPrimitive.paired j) (X.toPrimitive.sourcePrepared j) [e] := by
  apply routeB_orderedField_congr
  intro w hw
  rcases List.sublist_singleton.mp hw with rfl | rfl
  · simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
      Item5PrimitivePrefix.state, routeBTaylorSeed_ordinaryPrefix]
    rfl
  · simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, h]
    rfl

/-- Correcting the pair seed preserves the actual singleton read at every
depth. All children of a singleton carry at most one source. -/
theorem routeBTaylorSeed_bilinearRead {D : KernelChart} (X : Item5PrescribedExpansion D)
    (j : ℕ) (e : CoefficientRgEdge) (i t : Fin 2) :
    (routeBTaylorSeed X).toPrimitive.bilinearRead j e i t =
      X.toPrimitive.bilinearRead j e i t := by
  have hPrefix (k : ℕ) : (routeBTaylorSeed X).toPrimitive.sourcePrefix k (e, []) =
      X.toPrimitive.sourcePrefix k (e, []) := by
    induction k with
    | zero =>
      simp [Item5PrimitivePrefix.sourcePrefix, Item5PrescribedExpansion.toPrimitive, routeBTaylorSeed]
    | succ k ih =>
      have hField := routeBTaylorSeed_orderedField_singleton X k e ih
      change D.sourceR (k+1) e (orderedField ((routeBTaylorSeed X).toPrimitive.paired k)
        ((routeBTaylorSeed X).toPrimitive.sourcePrepared k) [e]) =
        D.sourceR (k+1) e (orderedField (X.toPrimitive.paired k) (X.toPrimitive.sourcePrepared k) [e])
      rw [hField]
  simp only [Item5PrimitivePrefix.bilinearRead, routeBTaylorSeed_orderedField_singleton X j e (hPrefix j)]

/-- Polarizing the ordered output restores the ordered carry, each self
contraction and every labelled branch on the same child family. -/
theorem routeB_orderedField_polarize {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let B (w : SourceWord) : Raw := fun k l y => (w.length.factorial : ℂ) * U w k l y
    (e.length.factorial : ℂ) * orderedField g U e n a x =
      B e n a x + (∑' d : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 d.datum (fun _ => B e) n a x) +
      ∑' k : ℕ, ∑' d : JetKernelOneStepColorDatum (k+2), ((k+2).factorial : ℂ)⁻¹ *
        ∑ f : Fin e.length → Fin (k+2),
          sourceRGRawColorContraction g (k+2) d (fun i => B (subword e f i)) n a x := by
  intro B
  have hSelf (d : JetKernelOneStepCanonicalSelfIndex) :
      (e.length.factorial : ℂ) * sourceRGRawColorContraction g 1 d.datum
        (fun _ => U e) n a x =
      sourceRGRawColorContraction g 1 d.datum (fun _ => B e) n a x := by
    have hs := routeB_colorContraction_mul g d.datum (fun _ => U e)
      (fun _ => (e.length.factorial : ℂ)) n a x
    rw [Fin.prod_univ_one] at hs
    exact hs.symm
  have hBranch (k : ℕ) (d : JetKernelOneStepColorDatum (k+2)) :
      (e.length.factorial : ℂ) * (((k+2).factorial : ℂ)⁻¹ *
        allocate e U (fun K => sourceRGRawColorContraction g (k+2) d K n a x)) =
      ((k+2).factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin (k+2),
        sourceRGRawColorContraction g (k+2) d (fun i => B (subword e f i)) n a x := by
    rw [mul_left_comm, routeB_allocate_field g e U d]
  simp only [orderedField, mul_add, ← tsum_mul_left, hSelf, hBranch, B]

/-- Polarizing the positive-source scalar yields the signed vacuum sum
on the polarized children. Each ordered vertex factorial is preserved. -/
theorem routeB_connectedScalar_polarize {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (he : e ≠ []) :
    let B (w : SourceWord) : Raw := fun k l y => (w.length.factorial : ℂ) * U w k l y
    (e.length.factorial : ℂ) * connectedScalar g U e =
      ∑' k : ℕ, ∑' d : SourceRGVacuumColorDatum (k+1), ((k+1).factorial : ℂ)⁻¹ *
        ∑ f : Fin e.length → Fin (k+1),
          sourceRGVacuumContraction g (k+1) d (fun i => B (subword e f i)) := by
  intro B
  have hBranch (k : ℕ) (d : SourceRGVacuumColorDatum (k+1)) :
      (e.length.factorial : ℂ) * (((k+1).factorial : ℂ)⁻¹ *
        allocate e U (sourceRGVacuumContraction g (k+1) d)) =
      ((k+1).factorial : ℂ)⁻¹ * ∑ f : Fin e.length → Fin (k+1),
        sourceRGVacuumContraction g (k+1) d (fun i => B (subword e f i)) := by
    rw [mul_left_comm, routeB_allocate_vacuum g e U d]
  simp only [connectedScalar, he, false_and, ite_false, ← tsum_mul_left, hBranch]

end TiltedIsing.Impl.RG.Packet3
