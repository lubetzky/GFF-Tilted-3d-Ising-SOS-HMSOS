-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingDegrees
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredOrderedFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # The shell coefficient tested on the restored projected family -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- At joint order `(r,q)`, at most four fermions enter per bare
insertion. This bound on the selection index is independent of the
ambient Fourier cutoff. -/
theorem referenceUV_bareSelections_eq_empty_of_degree_gt
    {r q f : ℕ} (hf : 4 * (r+q) < f) :
    referenceUV_bareSelections r q f = ∅ := by
  classical
  have hslots : Fintype.card (ReferenceUVBareSlot r q) ≤ 4 * (r+q) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    calc
      (∑ i : Fin (r+q), Fintype.card (Fin (referenceUV_bareDegree r q i))) ≤
          ∑ _i : Fin (r+q), 4 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fintype.card_fin, referenceUV_bareDegree]
        split_ifs <;> decide
      _ = 4 * (r+q) := by simp [Nat.mul_comm]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hcount := (Finset.mem_filter.mp hs).2.2
  have hle : firstTreeRoleCount (referenceUV_bareRole s) .external ≤
      Fintype.card (ReferenceUVBareSlot r q) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega
open scoped FirstSourceGaussianBanach

/-- Alternate fermion slots and symmetrize source slots after signed
Haar restoration of the exact ordered coefficient. -/
@[expose] noncomputable def referenceUV_torusRestoredCoefficient
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun χ' α' j' => referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ' α' M h n j')
    χ α j

/-- The restored family vanishes outside the bare fermion degree bound,
including when more Fourier generators are available on the carrier. -/
theorem referenceUV_torusRestoredCoefficient_eq_zero_of_degree_gt
    {r q f : ℕ} (hf : 4 * (r+q) < f)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j = 0 := by
  classical
  have hEmpty : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} :=
    ⟨fun s => by
      obtain ⟨s, hs⟩ := s
      rw [referenceUV_bareSelections_eq_empty_of_degree_gt hf] at hs
      exact Finset.notMem_empty s hs⟩
  letI := hEmpty
  simp [referenceUV_torusRestoredCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusRestoredOrderedCoefficient]

/-- The projected full-cell coefficient is independent of the
pin used when restoring its marked summands. -/
theorem referenceUV_torusRestoredCoefficient_anchor_eq
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n k := by
  exact referenceUV_symmetrizeCoefficient_anchor_eq
    (fun χ' α' a => referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ' α' M h n a)
    (fun χ' α' a b => referenceUV_torusRestoredOrderedCoefficient_anchor_eq
      L hL v hv χ' α' M h n a b) χ α j k

/-- The total variation of the restored family is finite after the
two signed permutation sums. -/
theorem referenceUV_torusRestoredCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j).variation := by
  exact referenceUV_symmetrizeCoefficient_finiteVariation
    (fun χ' α' a => referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ' α' M h n a)
    (fun χ' α' a => referenceUV_torusRestoredOrderedCoefficient_finiteVariation
      L hL v hv χ' α' M h n a) χ α j

/-- The restored projected family depends on the integrated band.
Enlarging the finite probe carrier above that band preserves the
coefficient measures, including their diagonal parts. -/
theorem referenceUV_torusRestoredCoefficient_eq_of_ambient
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M M' : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (hM' : h + (n : ℤ) ≤ M') (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M' h n j := by
  have hband (ω : Bool) (x : ℝ × ℝ) :
      referenceUV_spatialBand L hL M h n ω x =
      referenceUV_spatialBand L hL M' h n ω x := by
    unfold referenceUV_spatialBand
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [referenceTorus_finiteShell_eq_reflected_image L hL M _ (by omega) ω,
      referenceTorus_finiteShell_eq_reflected_image L hL M' _ (by omega) ω]
  have hCov {p : ℕ} (c d : Fin p → Bool) (x y : Fin p → ℝ × ℝ) :
      referenceUV_torusOccurrenceCovariance L hL M h n c d x y =
      referenceUV_torusOccurrenceCovariance L hL M' h n c d x y := by
    ext i k
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hband]
  have hmark (a : ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
      (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q)))
      (S : Finset (ForestPair (Fin (r+q))))
      (H : ContractionHistory a.contractedPairs S.toList.length) :
      a.markedDensity L hL M h n S H = a.markedDensity L hL M' h n S H := by
    funext y
    unfold ReferenceUVSelectedCoefficient.markedDensity
    rw [hCov]
  simp only [referenceUV_torusRestoredCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusRestoredOrderedCoefficient, referenceUV_restoredMarkedMeasure, hmark]

set_option backward.isDefEq.respectTransparency false in
/-- The projected restored family reads the same exact joint
coefficient of the regrouped formal shell step. -/
theorem referenceUV_torusShellStep_by_exteriorDegree_eq_restoredPairings
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL M v χ φ
    let X := fun i => ∫ z, B i z ∂μ i
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let heven : ∀ i, GrassmannEven (X i) := fun i => (H i).2
    let N := h + (n : ℤ)
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven)
    let U := referenceUV_labeledIncrement (fun S =>
      ∑ f ∈ Finset.range (2 * Fintype.card (ReferenceDensityTorusFieldMode L hL M) + 1),
        referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f)
    let E := referenceUV_evenTorusExpectation L hL h k M P
    let b := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ C : ℝ, ∀ y, ‖T α y‖ ≤ C) →
    b * (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
        (referenceUV_formalSourceShellStep E.toAddMonoidHom U) : Algebra.even d) =
      ∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j] := by
  classical
  intro m μ B X H heven N W U E b Q T hT hbound
  let A := fun (χ' : Fin q → Bool) (α' : Fin u.card → Bool × Bool) j' =>
    referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ' α' M h n j'
  change _ = ∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ y
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_symmetrizeCoefficient A χ α j]
  rw [referenceUV_symmetrizeCoefficient_pair_exterior A
    (fun χ' α' j' => referenceUV_torusRestoredOrderedCoefficient_finiteVariation
      L hL v hv χ' α' M h n j')
    (fun χ' α' j' j'' => referenceUV_torusRestoredOrderedCoefficient_anchor_eq
      L hL v hv χ' α' M h n j' j'') χ j u Q φ hT hbound]
  let a := referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))
  let F := referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)
  let z := b * (monomialBasis d).coord u ((coeff a F : Algebra.even d) : Algebra d)
  have hstep := referenceUV_torusFormalLog_fullLabel_shellStep_by_exteriorDegree L hL h k N M P X heven
  change coeff a (referenceUV_formalSourceShellStep E.toAddMonoidHom U) = coeff a F at hstep
  rw [hstep]
  change z = _
  have hpair (t : Equiv.Perm (Fin q)) :
      (∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; A (χ ∘ t.symm) α ((Equiv.refl _).sumCongr t j)]) = z := by
    let e := (Equiv.refl (Fin u.card)).sumCongr t
    let R := fun (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) => y ∘ e
    have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
    have ht (α : Fin u.card → Bool × Bool) :
        referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) = T α ∘ R := by
      funext y
      simpa [T, R, e, Equiv.Perm.one_def] using
        (referenceUV_exteriorCoefficientTest_permute u α Q φ (1 : Equiv.Perm (Fin u.card)) t y).symm
    have hr := referenceUV_torusFormalLog_coord_eq_restoredOrderedPairings (r := r)
      L hL M h n v hv (χ ∘ t.symm) (φ ∘ t.symm) (fun i => hφ (t.symm i))
      u (e j) P (fun α => by
        change Measurable (referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm))
        rw [ht α]
        exact (hT α).comp hR)
      (fun α => by
        obtain ⟨C, hC⟩ := hbound α
        refine ⟨C, fun y => ?_⟩
        change ‖referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y‖ ≤ C
        rw [ht α]
        exact hC (R y))
    refine hr.symm.trans ?_
    have hl := referenceUV_torusFormalLog_fullLabel_permute_sources (r := r)
      L hL M h N v hv χ φ hφ t P
    exact congrArg (fun w : Algebra.even d => b * (monomialBasis d).coord u w.val) hl
  simp_rw [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero q), one_mul]

end TiltedIsing.Impl.RG
