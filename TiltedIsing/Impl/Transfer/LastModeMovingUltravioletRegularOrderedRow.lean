-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularReanchor
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedSupport
import Mathlib.Tactic

/-! # The regular physical bulk row in the signed support chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The regular physical bulk row is the sum over canonical regular
input tuples, with the input lifts translated relative to the first
physical output. The size cutoff is taken on the original tuple so
that it agrees with the torus regular logarithm (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularBulkRow_eq_tsum_labelled_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (y : Fin 3 → ℂ) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (root : HexCoord ⧸ rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let a := min A.cstar (18 * A.shapeConstant)⁻¹
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    Summable (fun z => ‖f z‖) →
    (∑' z, if torusFirstStepImageBulkLarge T a z then 0 else f z) =
    ∑' m : ℕ, ∑' P : Regular m, ∑ b : Fin (m + 1) → Bool,
      ∑' z : (Fin (m + 1) → Γ) × (Fin (n + 1) → Γ),
        f (z.2, ⟨m, fun j => (firstBulkTranslatePattern
          ((z.1 j).val - infraredTorusImageEquiv Γ (root, 0)) (p P j), b j)⟩) := by
  intro Γ a f Regular p hf
  let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
  let F (v : J) := ∑' z : (Fin (n + 1) → Γ) ×
        {i : I // ∃ hi, torusFirstStepCanonicalTupleProject T i hi = v}, f (z.1, z.2.val)
  let large := torusFirstStepImageTorusLarge T a
  let term (v : J) := if large v then 0 else F v
  obtain ⟨hs, hsplit⟩ := lastMode_movingPhysicalBulkRegular_eq_tsum_torusTuples_of_summable
    Q L M sites D member r T hT y n q a (min_le_right _ _) hf.of_norm
  change Summable term at hs
  change (∑' z, if torusFirstStepImageBulkLarge T a z then 0 else f z) = ∑' v : J, term v at hsplit
  have hind : (∑' v : J, term v) = ∑' v : J, if large v then 0 else term v :=
    tsum_congr fun v => by by_cases hv : large v <;> simp [term, hv]
  rw [hsplit, hind, lastMode_movingRegularTuple_tsum A T term hs]
  apply tsum_congr
  intro m
  let t (P : Regular m) : J := ⟨m, fun j => .inl (P.val j).val⟩
  let z₀ := -infraredTorusImageEquiv Γ (root, 0)
  obtain ⟨e, he⟩ := lastMode_movingRegularTupleShift A T hT z₀ m
  change (∑' P : Regular m, term (t P)) = _
  rw [← e.tsum_eq (fun P => term (t P))]
  apply tsum_congr
  intro P
  have hreg : ¬ large (t (e P)) :=
    (lastMode_movingRegularTupleEquiv A T ⟨m, e P⟩).property
  have hsmall (j : Fin (m + 1)) :
      (rgPlanarPatternSize (p P j) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    dsimp only [p]
    rw [← A.planarLift_size T hT]
    exact P.property j
  let hi j := torusFirstTrees_canonicalLift_injective A T hT (P.val j)
  have hproj : t (e P) = (⟨m, fun j => .inl (torusFirstTrees_projectPlanarPattern T
      (firstBulkTranslatePattern z₀ (p P j))
      (lastMode_bulkTranslatePattern_quotient_inj z₀ (p P j) (hi j)))⟩ : J) := by
    apply congrArg (Sigma.mk m)
    funext j
    exact congrArg Sum.inl (he P j)
  change (if large (t (e P)) then 0 else F (t (e P))) = _
  rw [ite_eq_right hreg, hproj]
  exact lastMode_movingPhysicalBulkFibre_eq_sum_labelled_of_summable Q L M sites D member r
    T hT y n q (p P) z₀ hsmall hi hf

end TiltedIsing.Impl.Transfer
