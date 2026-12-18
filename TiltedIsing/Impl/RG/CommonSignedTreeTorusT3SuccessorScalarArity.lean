-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
import TiltedIsing.Impl.RG.GaussianPartialProjection
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Full finite-torus scalar rows by current-shell cumulant order

The input labels can record a source order, including zero, and a
primitive incoming occurrence at that order. Scalar emission imposes
zero outgoing field degree only. An input word keeps all its internal
fields, and the row retains the original tuple and contraction history.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann
open scoped FirstSourceGaussianBanach NNReal

/-- Scalar BBF occurrences for a tuple of even incoming words. In
degree zero there are no logarithmic rows. At positive cumulant
order the tuple keeps the original incoming labels and their order. -/
abbrev ScalarArityIndex {n : ℕ} {I : Type*} (word : I → List (Fin n × Bool))
    (d : ℕ) : Type _ :=
  match d with
  | 0 => PEmpty
  | d+1 => Σ p : Fin (d+1) → I,
      TorusFirstStepBBFCoordinateIndex (d := 0)
        (firstTreeInputWordFamily (word ∘ p)) (Prod.snd ∘ firstTreeInputSlotLabel (word ∘ p))

/-- The signed value of one scalar occurrence. The atom amplitudes
carry their own input normalization. The current-shell factorial is
paid once for the whole tuple. -/
@[expose] noncomputable def scalarArityRow {n : ℕ} {I : Type*}
    (C : Matrix (Fin n) (Fin n) ℂ) (word : I → List (Fin n × Bool)) (c : I → ℂ) :
    (d : ℕ) → ScalarArityIndex word d → ℂ
  | 0, h => PEmpty.elim h
  | d+1, ⟨p,h⟩ =>
    let label := firstTreeInputSlotLabel (word ∘ p)
    (((d+1).factorial : ℂ)⁻¹ * ∏ i, c (p i)) *
      torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily (word ∘ p))
        (Prod.snd ∘ label) (Prod.fst ∘ label) (Prod.fst ∘ label) (fun _ => 0) ∅ h

/-- The polynomial of an incoming word in the shell's black and
white generators. -/
@[expose] noncomputable def scalarArityWord {n : ℕ} (word : List (Fin n × Bool)) : Algebra n :=
  (word.map fun q => ExteriorAlgebra.ι ℂ (if q.2 then blackVector q.1 else whiteVector q.1)).prod

private theorem scalarLog_eq_tuple {n : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (Y : I → Algebra n) (d : ℕ) :
    let L := referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0)
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (∑ i, Y i)) d =
      ∑ p : Fin d → I, ((d.factorial : ℂ)⁻¹) *
        (monomialBasis 0).coord ∅ (gaussianCovarianceJointCumulant C (fun v => L (Y (p v)))) := by
  intro L
  let a : Algebra 0 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have ha (x : Algebra 0) : a x = (monomialBasis 0).coord ∅ x := by
    change a x = grassmannScalarPart 0 x
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  have h := congrArg a (firstSourceGaussianTupleCumulant_log_coefficient (m := d) C
    (fun i => L (Y i)))
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map] at h
  rw [show (∑ i, L (Y i)) = L (∑ i, Y i) from (map_sum L Y _).symm] at h
  have hser : PowerSeries.mk (fun m => ((m.factorial : ℂ)⁻¹) •
      a (externalCovarianceFunctional C (L (∑ i, Y i) ^ m))) =
      firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (∑ i, Y i) := by
    ext m
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
    congr 1
    rw [show externalCovarianceFunctional C (L ((∑ i, Y i) ^ m)) =
        gaussianCovarianceFunctional C ((∑ i, Y i) ^ m) • (1 : Algebra 0) from
      externalCovarianceFunctional_substitution_zero C _]
    simp [Algebra.smul_def, a]
  rw [hser] at h
  simpa only [map_sum, map_smul, smul_eq_mul, ha] using h.symm

/-- The finite presentation yields the formal coefficient in each
current-shell arity. This includes arbitrary zero-source atoms and
uses the full prepared interaction as the input to the moment series. -/
theorem scalarArity_hasSum_of_finiteWordSum {n : ℕ} {I : Type*} [Fintype I]
    (C : Matrix (Fin n) (Fin n) ℂ) (word : I → List (Fin n × Bool)) (c : I → ℂ)
    (heven : ∀ i, Even (word i).length) (d : ℕ) :
    HasSum (scalarArityRow C word c d)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional C) (∑ i, c i • scalarArityWord (word i))) d) := by
  cases d with
  | zero =>
    simp [firstSourceOrdinaryLogCoefficient, ScalarArityIndex]
  | succ d =>
    let scalarArityNonempty : Nonempty (Fin (d+1)) := ⟨0⟩
    let row (h : Σ p : Fin (d+1) → I, TorusFirstStepBBFCoordinateIndex (d := 0)
        (firstTreeInputWordFamily (word ∘ p)) (Prod.snd ∘ firstTreeInputSlotLabel (word ∘ p))) :=
      scalarArityRow C word c (d+1) h
    change HasSum row _
    suffices h : (∑ h, row h) =
        firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (gaussianCovarianceFunctional C) (∑ i, c i • scalarArityWord (word i))) (d+1) by
      rw [← h]
      exact hasSum_fintype _
    rw [scalarLog_eq_tuple C (fun i => c i • scalarArityWord (word i)), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    let words := word ∘ p
    let label := firstTreeInputSlotLabel words
    let L := referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0)
    let vec := fun q : Fin n × Bool => if q.2 then blackVector q.1 else whiteVector q.1
    let v := firstTreeOriginalFastVectors (d := 0) (Prod.snd ∘ label) (Prod.fst ∘ label)
      (Prod.fst ∘ label)
    let M := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod
      (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0)
    have hL : L = ExteriorAlgebra.map M := by
      unfold L M referenceUV_externalSubstitution
      congr 1
      apply LinearMap.ext
      intro x
      exact Prod.ext (add_zero _) (zero_add _)
    have hv : v = (M ∘ vec) ∘ label := by
      funext j
      simp only [v, firstTreeOriginalFastVectors, vec, M, Function.comp_apply, LinearMap.prod_apply,
        Function.prod, LinearMap.id_apply, LinearMap.zero_apply]
    have hin (i : Fin (d+1)) :
        L (c (p i) • scalarArityWord (word (p i))) =
          c (p i) • (firstTreeInputWordFamily words).insertion v i := by
      rw [hv, firstTreeInputWordFamily_insertion words (M ∘ vec) i, hL]
      simp only [scalarArityWord, map_smul, map_list_prod, List.map_map, Function.comp_def,
        ExteriorAlgebra.map_apply_ι, words, vec]
    have hbbf := torusFirstStep_cumulantCoordinate_eq_bbfSum C
      (firstTreeInputWordFamily words) (Prod.snd ∘ label) (Prod.fst ∘ label) (Prod.fst ∘ label)
      (fun _ => (0 : GeneratorSpace 0)) ∅ (fun i => c (p i))
      (firstTreeInputWordFamily_even words fun i => heven (p i))
    change (∑ h, scalarArityRow C word c (d+1) ⟨p,h⟩) =
      ((d+1).factorial : ℂ)⁻¹ * (monomialBasis 0).coord ∅
        (gaussianCovarianceJointCumulant C (fun i => L (c (p i) • scalarArityWord (word (p i)))))
    simp_rw [hin]
    have hzero : v + (fun _ => ((0 : GeneratorSpace n), (0 : GeneratorSpace 0))) = v :=
      add_zero v
    rw [← hzero, hbbf]
    rw [torusFirstStep_bbfCoordinateSum_eq_tsum, tsum_fintype, ← mul_assoc, Finset.mul_sum]
    rfl

/-- A joint envelope over arities and scalar rows on a single source
ball. The envelope may depend on the shell and the torus. -/
@[expose] def ScalarArityEnvelope {X : Type*} [Norm X] {I : ℕ → Type*}
    (v : X → (Σ d, I d) → ℂ) (R : ℝ) : Prop :=
  ∃ b : (Σ d, I d) → ℝ≥0, Summable (fun h => (b h : ℝ)) ∧
    ∀ x, ‖x‖ ≤ R → ∀ h, ‖v x h‖ ≤ b h

/-- A joint envelope and a signed sum at each arity imply precisely
the scalar mass needed by the physical successor. -/
theorem preparedMass_of_rows {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {R : ℝ} {I : ℕ → Type*} (v : CoefficientRgFiniteSource E → (Σ d, I d) → ℂ)
    (hEnvelope : ScalarArityEnvelope v R)
    (hRows : ∀ X, ‖X‖ ≤ R → ∀ d, HasSum (fun i : I d => v X ⟨d,i⟩)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1))
        (preparedInteraction G A V Z k X)) d)) :
    ∀ X, ‖X‖ ≤ R → ScalarConnectedMass G A V Z k X := by
  intro X hX
  obtain ⟨b, hb, hBound⟩ := hEnvelope
  have h := hb.of_nonneg_of_le (fun i => norm_nonneg _) (hBound X hX)
  have hh := (summable_sigma_of_nonneg (f := fun i => ‖v X i‖) (fun i => norm_nonneg _)).mp h
  unfold ScalarConnectedMass
  apply hh.2.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro d
  rw [← (hRows X hX d).tsum_eq]
  exact norm_tsum_le_tsum_norm (hh.1 d)

/-- The scalar rows first recover the unbased augmentation ratio.
In particular the same identity holds at zero source. -/
theorem augmentationRatio_eq_exp_rowSum_of_rows {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {I : ℕ → Type*} (v : (Σ d, I d) → ℂ) (X : CoefficientRgFiniteSource E)
    (hEven : GrassmannEven (Z X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0)
    (hAbs : Summable (fun h => ‖v h‖))
    (hRows : ∀ d, HasSum (fun i : I d => v ⟨d,i⟩)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (gaussianCovarianceFunctional (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1))
        (preparedInteraction G A V Z k X)) d)) :
    augmentationRatio G A V Z k X = Complex.exp (∑' h, v h) := by
  have hh := (summable_sigma_of_nonneg (f := fun i => ‖v i‖) (fun i => norm_nonneg _)).mp hAbs
  have hMass : ScalarConnectedMass G A V Z k X := by
    unfold ScalarConnectedMass
    apply hh.2.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro d
    rw [← (hRows d).tsum_eq]
    exact norm_tsum_le_tsum_norm (hh.1 d)
  rw [augmentationRatio_eq_exp_of_scalarConnectedMass G A V Z k X hEven hVac hMass, hAbs.of_norm.tsum_sigma]
  congr 1
  exact tsum_congr (fun d => (hRows d).tsum_eq.symm)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
