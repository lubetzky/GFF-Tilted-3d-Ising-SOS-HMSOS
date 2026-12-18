-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionRowContactLimit
import TiltedIsing.Impl.Reference.PositionQuarticContactLimit
import TiltedIsing.Impl.Reference.PositionQuarticSignReadout

/-! # Large-period limit of the signed quartic row -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

section UndividedRows

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k})

/-- The quartic contact of a signed torus Wick row with divisor one. -/
@[expose] noncomputable def nativePositionUndividedRowQuarticContact
    (L : ℝ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))] : ℂ :=
  let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k
  nativePositionContactAmplitude (K.trim (fun l => labels.directions _ (p l))
      (nativePositionSourceDegree_le 0))
    (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L) ((2 : ℝ)^j)⁻¹
      (inv_pos.mpr (pow_pos zero_lt_two _))) K.colors 1
    (nativePositionUndividedTupleRow labels D g j L U p k)
    (.inr nativePositionLocalQuarticColors)

/-- The quartic contact of a signed plane Wick row with divisor one. -/
@[expose] noncomputable def nativePositionUndividedRowQuarticContactP : ℂ :=
  let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k
  nativePositionContactAmplitude (K.trim (fun l => labels.directions _ (p l))
      (nativePositionSourceDegree_le 0))
    nativePositionTrimGeometryP K.colors 1 (nativePositionUndividedTupleRowP labels D g j U p k)
    (.inr nativePositionLocalQuarticColors)

end UndividedRows

/-- The raw quartic contact of one undivided row converges on positive periods. -/
theorem selectedPositionUndividedRow_quarticContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (hSlots : ∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val))
    (U : NativePositionWords labels) (_ : ∀ n l, IsFiniteMeasure (U n l).variation)
    (κ : ℝ) (hκ : 0 ≤ κ) (hcap : κ ≤ κ₀) (r : ℕ) (p : NativePositionShellTuple I 0 r)
    (hWin : ∀ l : Fin (r+1),
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U _ (p l)).variation) < ⊤)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}),
    let D := packet7C3SelectedChart P i
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        haveI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L.1)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
            (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
        nativePositionUndividedRowQuarticContact labels D g j U p k L.1)
      (comap Subtype.val atTop)
      (𝓝 (nativePositionUndividedRowQuarticContactP labels D g j U p k)) := by
  obtain ⟨κ₀, hκ₀, hLimit⟩ := selectedPositionRetainedSubset_quarticContact_tendsto P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz I labels hDirs hSlots U hFinite κ hκ hcap r p hWin k D
  letI : ∀ n l, IsFiniteMeasure (U n l).variation := hFinite
  let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k
  let dirs := fun l => labels.directions _ (p l)
  by_cases hf : K.degree = 4
  · by_cases ho : ordinaryJetOrder (K.directions dirs) = 0
    · exact hLimit i g j hz K 0 dirs (fun l a => hDirs _ _ a)
        (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
        (fun l => hSlots _ (p l)) (fun l => U _ (p l)) (fun _ => 1) 1 1
        (.inr nativePositionLocalQuarticColors) hf ho κ hκ hcap hWin
    · have vanish {f : ℕ} {d : Fin f → List (Fin 2)} (h : f = 4)
          (hd : ordinaryJetOrder d ≠ 0) (tr : NativePositionTrim f 0 d)
          (G : NativePositionTrimGeometry) (β : Fin f → Bool × Bool)
          (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
          nativePositionContactAmplitude (m := 0) tr G β 1 μ
            (.inr nativePositionLocalQuarticColors) = 0 := by
        subst f
        rw [nativePositionContactAmplitude_canonical_quartic, if_neg hd]
      simp only [nativePositionUndividedRowQuarticContact, nativePositionUndividedRowQuarticContactP,
        vanish hf ho]
      exact tendsto_const_nhds
  · have hZero (G : NativePositionTrimGeometry)
        (μ : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) :
        nativePositionContactAmplitude (m := 0)
          (K.trim dirs (nativePositionSourceDegree_le 0)) G K.colors 1 μ
          (.inr nativePositionLocalQuarticColors) = 0 :=
      dite_eq_right hf
    simp only [K, dirs] at hZero
    simp only [nativePositionUndividedRowQuarticContact, nativePositionUndividedRowQuarticContactP,
      hZero]
    exact tendsto_const_nhds

end TiltedIsing.Impl.Reference.Packet7R1
