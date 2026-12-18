-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionSubsetPairing
public import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
import Mathlib.Tactic

/-! # Restored-word readout of a shared torus subset

The test of the shared torus row of a retained subset is the rooted
factor times the sum, over the Wick histories, of the area-normalized
signed tests of the restored incoming words (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann TwoBlock

/-- The ordered retained exterior word of the native subset pairing has
unit coefficient. -/
theorem nativeCenteredRetainedWord_coord_eq_one (n : ℕ) :
    (monomialBasis n).coord (Finset.univ.image (@nativeCenteredRetainedGenerator n))
      (ExteriorAlgebra.ιMulti ℂ n (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1)) = 1 := by
  classical
  let e : Fin n ↪ Fin (2*n) := ⟨nativeCenteredRetainedGenerator,
    fun _ _ h => Fin.ext (congrArg (fun v : Fin (2*n) => v.val) h)⟩
  let u := Finset.univ.map e
  have hu : u.card = n := by simp [u]
  have hu' : u = Finset.univ.image (@nativeCenteredRetainedGenerator n) := Finset.map_eq_image e _
  rw [← hu']
  have he : (u.orderEmbOfFin hu : Fin n → Fin (2*n)) = nativeCenteredRetainedGenerator := by
    symm
    apply Finset.orderEmbOfFin_unique hu
    · intro i
      exact Finset.mem_map_of_mem e (Finset.mem_univ i)
    · exact fun _ _ h => h
  have hw : monomialBasis n u = ExteriorAlgebra.ιMulti ℂ n
      (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1) := by
    change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra u = _
    rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*n))) hu,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change ExteriorAlgebra.ιMulti ℂ n (fun l => Pi.basisFun ℂ _ (u.orderEmbOfFin hu l)) = _
    simp only [he, Pi.basisFun_apply]
  rw [← hw, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The bounded test of the shared torus row of a retained subset equals
the rooted factor times the sum over Wick histories of the area-normalized
tests of the restored signed words. The exterior word has unit
coefficient, so the history rows carry no further scalar. -/
theorem selectedPositionTorusRetainedSubset_pair_eq_restoredWordSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i l, (dirs i l).length ≤ 2) (hEven : ∀ i, Even (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (Bd : ℝ) (hBound : ∀ x, ‖F x‖ ≤ Bd)
    (exterior : Fin K.degree → GeneratorSpace K.degree) (u : Finset (Fin (2*K.degree)))
    (hUnit : (monomialBasis K.degree).coord u (ExteriorAlgebra.ιMulti ℂ K.degree exterior) = 1) :
    let D := packet7C3SelectedChart P i
    let T := (packet7InitialRadius D / 2) * L
    let A := K.occurrences
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let factor : ℂ := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
        K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U
          inputScale orderFactor]) =
      factor * ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeMixedLabelledRestoredWordTest D g j L A exterior u
          H.1.val H.2.val K.pick χ ψ dirs keepSource anchor F y
          ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
  classical
  intro D T A χ ψ anchor factor τ
  obtain ⟨B, κ₀, _, hκ₀, hHist⟩ := selectedPositionTorusHistory_weightedCoefficient P
  have hRow (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
          A K.pick H root χ ψ dirs keepSource anchor U 1).variation ∧
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
            A K.pick H root χ ψ dirs keepSource anchor U 1]) =
          ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeMixedLabelledRestoredWordTest D g j L A exterior u
            H.1.val H.2.val K.pick χ ψ dirs keepSource anchor F y
            ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
    obtain ⟨coeff, hCoeff, hMass, -⟩ := hHist i g j hz hL 0 le_rfl hκ₀.le
      A exterior u K.pick χ ψ keepSource anchor dirs hDirs rfl rfl H hEven K.degree_even root
    have hEq : coeff U = nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
        A K.pick H root χ ψ dirs keepSource anchor U 1 := by
      rw [hCoeff U]
      exact congrArg _ hUnit
    obtain ⟨hFin, -, hTest⟩ := hMass U
    rw [← hEq]
    exact ⟨hFin, hTest F hF Bd hBound⟩
  rw [NativePositionRetainedSubset.coefficient_pair_eq_historySum_of_finiteRows K
    (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor
    F hF Bd hBound (fun H => (hRow H).1)]
  exact congrArg (factor * ·) (Finset.sum_congr rfl fun H _ => (hRow H).2)

/-- The bounded test of the shared torus row of a retained subset is the
order factor and incoming field conversions times the native signed subset
pairing on the same slots. With `orderFactor = 1` and unit conversions this
is the pairing hypothesis of
`nativeSquareConnectedTuple_maskedCoord_of_subsetRows`. -/
theorem selectedPositionTorusRetainedSubset_pair_eq_nativeSubsetPair
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i l, (dirs i l).length ≤ 2) (hEven : ∀ i, Even (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → List (Fin 2)) →
      ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable (test K.degree K.colors (K.directions dirs)))
    (Bd : ℝ) (hBound : ∀ x, ‖test K.degree K.colors (K.directions dirs) x‖ ≤ Bd) :
    let D := packet7C3SelectedChart P i
    let factor : ℂ := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
    (∫ᵛ x, test K.degree K.colors (K.directions dirs) x ∂[ContinuousLinearMap.mul ℝ ℂ;
        K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U
          inputScale orderFactor]) =
      factor * nativeMixedLabelledTorusSubsetPair D g j L root β dirs keepSource U K.slots test := by
  classical
  intro D factor
  rw [selectedPositionTorusRetainedSubset_pair_eq_restoredWordSum P i g j hz hL K root dirs
      hDirs hEven keepSource inputScale orderFactor U _ hF Bd hBound
      (fun l => Pi.single (nativeCenteredRetainedGenerator l) 1)
      (Finset.univ.image (@nativeCenteredRetainedGenerator K.degree))
      (nativeCenteredRetainedWord_coord_eq_one K.degree),
    nativePositionTorusSubsetPair_eq_historySum D g j L K root dirs keepSource U test]

end TiltedIsing.Impl.Reference.Packet7R1
