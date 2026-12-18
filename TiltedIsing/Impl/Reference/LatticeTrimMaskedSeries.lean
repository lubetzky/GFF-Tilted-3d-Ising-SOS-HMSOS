-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeSamplerGeometry
public import TiltedIsing.Impl.Reference.LatticeReconstructedWord
import all TiltedIsing.Impl.Reference.LatticeConnectedOrder
import Mathlib.Tactic

/-! # Fixed-weight lattice reconstruction of signed Taylor branches -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- Bounded-arity continuum Taylor branches have signed lattice representatives
with the same receiving words and a fixed mass bound. The same reconstruction
acts on both families before their difference is measured. The estimate preserves
their degree weight, engineering scale, and spatial radius, including for a
quartic branch carrying a single source. -/
theorem exists_nativeJetF54TrimMaskedFamily_at_outgoingPlateau :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ), 0 < L →
        let c := packet7InitialRadius G
        let T := c/2*L
        let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
        let site := e ∘ rgIntegerDisplacement
        ∀ (r : ℝ), 0 ≤ r → r ≤ ((2 : ℝ)^j)⁻¹ →
        ∀ {I : Type*} {m N : ℕ} (f : I → ℕ),
        (∀ i, Nonempty (Fin (f i) ⊕ Fin m)) → (∀ i, f i + m ≤ N) →
        ∀ (κ ρ s : ℝ) [Fact (0 < T)] [Fact (0 < r*T)], 0 ≤ κ → κ ≤ κ₀ →
        ∀ (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
          (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
          let K := (max 1 B)^N
          let M := nativeJetFamilyMass f T κ ρ s r dirs
          let Q := nativeReceivingLowModeProjection c L (j+1)
          ∃ (X Y : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ),
            (∀ i, IsFiniteMeasure (X i).variation ∧ IsFiniteMeasure (Y i).variation) ∧
            (∀ i E, MeasurableSet E →
              Disjoint E (range (fun z : (Fin (f i) ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
              X i E = 0 ∧ Y i E = 0) ∧
            (∀ i a,
              Q (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (X i)) =
                Q (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)) ∧
              Q (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (Y i)) =
                Q (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (V i))) ∧
            M X ≤ K * M U ∧ M Y ≤ K * M V ∧
            M (fun i => X i - Y i) ≤ K * M (fun i => U i - V i) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := exists_nativeJetC3F54Row_outgoingWeight_le
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro G j L hL c T e site r hr hrR I m N f hSlots hArity κ ρ s _ _ hκ hκcap
    β dirs U V _ _ K M Q
  let B' := max 1 B
  have hB' : B' ≠ ⊤ := (max_lt_iff.mpr
    ⟨ENNReal.one_lt_top, hB.lt_top⟩).ne
  have hb : 1 ≤ B'.toNNReal := by
    exact_mod_cast (show (1 : ℝ≥0∞) ≤ (B'.toNNReal : ℝ≥0∞) by
      rw [ENNReal.coe_toNNReal hB']; exact le_max_left _ _)
  let k := (jetF54SamplingKernel G).kernel G.shell (j+1)
  let P x z := k (e.symm x - rgIntegerDisplacement z)
  have hP z : Measurable (fun x => P x z) :=
    ((jetF54SamplingKernel G).continuous G.shell (j+1)).measurable.comp
      (e.symm.continuous.measurable.sub_const _)
  have hRow (x : ℝ × ℝ) : (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • site z)) * ‖P x z‖ₑ) ≤ B'.toNNReal := by
    rw [ENNReal.coe_toNNReal hB']
    exact (H G j κ hκ hκcap r hr hrR x).trans (le_max_right _ _)
  have hunweighted := unweighted_row_le_of_weighted r κ hκ site P B'.toNNReal hRow
  let J (i : I) := (Fin (f i) ⊕ Fin m) → ℝ × ℝ
  let lift i (F : VectorMeasure (J i) ℂ) := nativeJetReconstructRow site (fun _ => P) F
  have hfin i (F : VectorMeasure (J i) ℂ) [IsFiniteMeasure F.variation] :
      IsFiniteMeasure (lift i F).variation :=
    nativeJetReconstructRow_finite_of_row_le site (fun _ => P) (fun _ => hP)
      (fun _ => B'.toNNReal) (fun _ => hunweighted) F
  have hMass (F : ∀ i, VectorMeasure (J i) ℂ) : M (fun i => lift i (F i)) ≤ K * M F := by
    have hK : K = (↑B'.toNNReal : ℝ≥0∞)^N := by rw [ENNReal.coe_toNNReal hB']
    change (∑' i, nativeJetMass T κ ρ s r (dirs i) (lift i (F i))) ≤
      K * (∑' i, nativeJetMass T κ ρ s r (dirs i) (F i))
    rw [hK, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    let := hSlots i
    exact nativeJetReconstructRow_mass_le_of_arity_bound (hArity i) T κ ρ s r hκ (dirs i)
      site (fun _ => P) (fun _ => hP) B'.toNNReal hb (fun _ => hRow) (F i)
  have hRead i (F : VectorMeasure (J i) ℂ) [IsFiniteMeasure F.variation] (a : ℂ) :
      Q (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (lift i F)) =
        Q (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) F) :=
    nativeJetF54Row_receivingWord G (j+1) L hL a (β i) (dirs i) F (hfin i F)
  refine ⟨fun i => lift i (U i), fun i => lift i (V i), fun i => ⟨hfin i _, hfin i _⟩,
    ?_, fun i a => ⟨hRead i (U i) a, hRead i (V i) a⟩, hMass U, hMass V, ?_⟩
  · intro i E hE hdisj
    exact ⟨nativeJetReconstructRow_apply_eq_zero_of_disjoint _ _ _ E hE hdisj,
      nativeJetReconstructRow_apply_eq_zero_of_disjoint _ _ _ E hE hdisj⟩
  · have hsub (i : I) : lift i (U i) - lift i (V i) = lift i (U i - V i) :=
      nativeJetReconstructRow_sub_of_row_le site (fun _ => P) (fun _ => hP)
        (fun _ => B'.toNNReal) (fun _ => hunweighted) (U i) (V i)
    simp_rw [hsub]
    exact hMass _

end TiltedIsing.Impl.Reference.Packet7R1
