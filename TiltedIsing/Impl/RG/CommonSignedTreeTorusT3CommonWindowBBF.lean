-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CommonUpperWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NestedBBF
import Mathlib.Tactic

/-! # The signed BBF difference on a common short internal window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Native BBF history before the quotient projection, with the original
deletions and the original selected and residual owners. -/
@[expose] def physicalT3UpperBBFHistory {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)}
    {word : SourceWord} {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a word S) : PhysicalT3BBFHistory (s + 1) :=
  ⟨q, v.2.2.2.1.val, v.2.2.2.1.property, a.blackVertex, a.whiteVertex,
    v.2.2.2.2.val, v.2.2.2.2.property⟩

private theorem physicalT3UpperBBFHistory_row {s q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)}
    {word : SourceWord} {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a word S) (C : Matrix (Fin q) (Fin q) ℂ)
    (U : Fin (s + 1) → ℂ) :
    (physicalT3UpperBBFHistory v).row
      (a.wickSign * (contractionHistorySign v.2.2.2.2.val : ℂ)) U C =
      renormalizedVertexBBFChannel a C v.2.2.2.1.val v.2.2.2.2.val * ∏ i, U i := by
  simp only [physicalT3UpperBBFHistory, PhysicalT3BBFHistory.row, outerBBFProduct,
    renormalizedVertexBBFChannel, outerResidualIntegral, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  ac_rfl

/-- At each native upper address, telescope the torus and plane BBF
weights with their own child coefficients and covariance matrices.
The torus coefficient uses the same ordered child slots after quotient
projection. The residual changes retain their grouped cofactors. -/
theorem physicalT3CommonWindowBBF_sub_eq_sum_changes
    (T : RGTorusShape) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) {word lifted : SourceWord}
    (hw : word.length = lifted.length)
    (P : Finset (Fin (q + q) → JetLeg × Pt)) (root : Pt)
    (hshort : ∀ z ∈ P, ∀ j, momentumNorm (rgIntegerDisplacement
      (torusFirstStepModeCoordinates.symm ((z j).2 - root))) < vacuumTreeSystole T / 4)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (gN : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (gP : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (KN : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Q[T]) → ℂ)
    (KP : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Pt) → ℂ)
    (v : PhysicalT3ProductionVertex a lifted P) :
    let N := physicalT3ProjectInternalWindow T P
    let e := physicalT3ShortInternalWindowEquiv T P root hshort
    let p := physicalT3PlaneUpperWindowEquiv Γ[T] a hw e v
    let d := physicalT3QuotientProductionEquiv Γ[T] a word N p
    let u := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ[T] N)
      α (fun j => (x j : Q[T]).out) p
    let y := physicalT3PlaneChildWord α x v
    let K (i : Fin (s + 1)) := KN i (subword word (v.1 ∘ finCongr hw) i)
      (physicalT3QuotientLeg Γ[T] ∘ y i)
    let L (i : Fin (s + 1)) := KP i (subword lifted v.1 i) (y i)
    let CN := jetKernelOneStepCovariance
      (fun l r => gN (physicalT3QuotientLeg Γ[T] l) (physicalT3QuotientLeg Γ[T] r))
      v.2.2.1.val
    let CP := jetKernelOneStepCovariance gP v.2.2.1.val
    let H := physicalT3UpperBBFHistory v
    let sign := a.wickSign * (contractionHistorySign v.2.2.2.2.val : ℂ)
    let prefactor := physicalT3CutoffVertexFactor lifted v.1 v.2.1 *
      jetKernelOneStepDatumNormalization a
    (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance gN d.2.2.1.val)
        p.2.2.2.1.val p.2.2.2.2.val) *
      (∏ i, KN i (subword word p.1 i) (physicalT3QuotientLeg Γ[T] ∘ u.children i)) -
      physicalT3PlaneVertexFactor gP v * (∏ i, L i) =
    ∑ j : H.Change, prefactor * H.changeRow sign K L CN CP j := by
  intro N e p d u y K L CN CP H sign prefactor
  have he (z : ↥P) : (e z).val = physicalT3QuotientLeg Γ[T] ∘ z.val := rfl
  have hf (i : Fin (s + 1)) :
      (physicalT3QuotientLeg Γ[T] ∘ u.children i) = physicalT3QuotientLeg Γ[T] ∘ y i := by
    funext j
    exact (physicalT3PlaneUpperWindowEquiv_child Γ[T] a hw e he α x v i j).symm
  have ha : p.1 = v.1 ∘ finCongr hw := rfl
  have hwgt := physicalT3PlaneUpperWindowEquiv_vertexFactor Γ[T] a hw e he gN v
  change (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance gN d.2.2.1.val)
        p.2.2.2.1.val p.2.2.2.2.val) = _ at hwgt
  rw [hwgt]
  simp_rw [hf, ha]
  change (prefactor * renormalizedVertexBBFChannel a CN v.2.2.2.1.val v.2.2.2.2.val) *
      (∏ i, K i) -
    (prefactor * renormalizedVertexBBFChannel a CP v.2.2.2.1.val v.2.2.2.2.val) *
      (∏ i, L i) = _
  have hN : H.row sign K CN =
      renormalizedVertexBBFChannel a CN v.2.2.2.1.val v.2.2.2.2.val * ∏ i, K i :=
    physicalT3UpperBBFHistory_row v CN K
  have hP : H.row sign L CP =
      renormalizedVertexBBFChannel a CP v.2.2.2.1.val v.2.2.2.2.val * ∏ i, L i :=
    physicalT3UpperBBFHistory_row v CP L
  calc
    _ = prefactor * (H.row sign K CN - H.row sign L CP) := by rw [hN, hP]; ring
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun z => prefactor * z)
        (outerBBFProduct_sub_eq_sum_firstChanges H.tree H.spanning H.black H.white H.history
          sign K L CN CP)

end TiltedIsing.Impl.RG.Packet3

