-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedRows
import TiltedIsing.Impl.RG.TruncatedExpectationSigns
import Mathlib.Tactic

/-! # Signed plane correction rows of one tagged UV primitive -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory Filter
open scoped Topology

private theorem binaryOnePairChannel
    (a : GaussianOccurrenceFamily (Fin 2) (1 + 1 + 4)) (C : Matrix (Fin 1) (Fin 1) ℂ)
    (S : Finset (ForestPair (Fin 2))) (hS : S ∈ wickSpanningTrees)
    (c : ContractionHistory 1 S.toList.length) :
    renormalizedVertexBBFChannel a C S c = a.wickSign * C 0 0 := by
  have hr : S.toList.length = 1 := by
    simpa using wickSpanningTrees_card hS
  have hOne {r : ℕ} (hr : r = 1) (c' : ContractionHistory 1 r) :
      contractionHistorySign c' = 1 ∧ contractionCovarianceProduct C c' = C 0 0 := by
    subst r
    change Fin 1 × Fin 1 × Unit at c'
    rcases c' with ⟨i, j, u⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim u ()]
    simp [contractionHistorySign, contractionCovarianceProduct]
  obtain ⟨hsign, hc⟩ := hOne hr c
  have hdet (t : S → ℝ) :
      (wickResidualMatrix S a.blackVertex a.whiteVertex C t c).det = 1 := by
    have hdim : 1 - S.toList.length = 0 := by omega
    letI residualEmpty : IsEmpty (Fin (1 - S.toList.length)) := ⟨fun i =>
      (Nat.not_lt_zero i.val) (hdim ▸ i.isLt)⟩
    exact Matrix.det_isEmpty
  simp only [renormalizedVertexBBFChannel, hsign, hc, Units.val_one, Int.cast_one,
    mul_one, hdet, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hvol : volume (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  rw [setIntegral_const]
  simp [measureReal_def, hvol]

/-- The first branching correction has one tagged quartic child and one
untagged local quadratic. For this ordering of the child slots the
selection has one BBF edge and an empty residual determinant. The signed
coefficient keeps the input factorials and the connected-order factor. -/
theorem physicalT3_taggedUVQuartic_oneCompensatorRow
    {a : GaussianOccurrenceFamily (Fin 2) (1 + 1 + 4)}
    {S : Finset (Fin (1 + 1) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (v : PhysicalT3ProductionVertex a [] S)
    (h₄ : (a.words 0).length = 4) (h₂ : (a.words 1).length = 2)
    (b : Raw) {p} (α : Fin 4 → JetLeg) (x : Fin 4 → Pt)
    (ω : Fin 2) (j : JetMultiIndex) (z : Pt) (κ : ℂ)
    (hword : physicalT3PlaneChildWord α x v 1 ∘ Fin.cast h₂.symm =
      fun i => (jetQuadraticWord ω j i, z)) :
    let y (i : Fin 2) := physicalT3PlaneChildWord α x v i
    let P := b (a.words 0).length (Prod.fst ∘ y 0) (Prod.snd ∘ y 0)
    let J := (jetLocalQuadratic p ω j κ).value (a.words 1).length
      (Prod.fst ∘ y 1) (Prod.snd ∘ y 1)
    HasDerivAt (fun u : ℂ => physicalT3PlaneVertexFactor g v * ((u * P) * J))
      (((Equiv.Perm.sign v.2.1 : ℂ) * a.wickSign /
          ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ))) *
        g (v.2.2.1.val 0) (v.2.2.1.val 1) * P * κ) 0 := by
  intro y P J
  have hJ : J = κ := by
    have hj {n : ℕ} (hn : n = 2) (Y : Fin n → JetLeg × Pt)
        (hY : Y ∘ Fin.cast hn.symm = fun i => (jetQuadraticWord ω j i, z)) :
        (jetLocalQuadratic p ω j κ).value n (Prod.fst ∘ Y) (Prod.snd ∘ Y) = κ := by
      subst n
      have he : Y = fun i => (jetQuadraticWord ω j i, z) := by simpa using hY
      rw [he]
      exact jetLocalQuadratic_canonical p ω j κ z
    exact hj h₂ (y 1) hword
  have hF : physicalT3PlaneVertexFactor g v =
      ((Equiv.Perm.sign v.2.1 : ℂ) * a.wickSign /
          ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ))) *
        g (v.2.2.1.val 0) (v.2.2.1.val 1) := by
    rw [physicalT3PlaneVertexFactor, binaryOnePairChannel _ _ _ v.2.2.2.1.property]
    have hf (i : Fin 2) : (subword ([] : SourceWord) v.1 i).length = 0 := rfl
    have hprod : (∏ i : Fin 2, ((a.words i).length.factorial : ℂ)) =
        ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)) := by
      rw [Fin.prod_univ_two, h₄, h₂]
    simp only [physicalT3CutoffVertexFactor, hf, jetKernelOneStepDatumNormalization,
      hprod, List.length_nil, Nat.factorial_zero, Nat.cast_one,
      mul_one, jetKernelOneStepCovariance, show Fin.castAdd 1 (0 : Fin 1) = 0 from rfl,
      show Fin.natAdd 1 (0 : Fin 1) = 1 from rfl]
    norm_num [Nat.factorial]
    ring
  have h := (((hasDerivAt_id (0 : ℂ)).mul_const P).mul_const J).const_mul
    (physicalT3PlaneVertexFactor g v)
  simpa only [id_eq, hF, hJ, one_mul, mul_assoc] using h

/-- Exhaustion preserves the sign of every omitted entry. The correction
rows may already include the common retained-leg test and upper factor.
A finite correction window has the full signed complement on the
original row carrier. -/
theorem physicalT3_taggedUVQuartic_cutCorrection_eq_full_sub_complement_of_hasSum
    {R : Type*} [DecidableEq R] (row : R → ℂ)
    (cut : Finset R) (planeCarry fullCorrection : ℂ)
    (h : HasSum row fullCorrection) :
    planeCarry + ∑ r ∈ cut, row r =
      (planeCarry + fullCorrection) - ∑' r : {r : R // r ∉ cut}, row r.val := by
  have hs : (∑ r ∈ cut, row r) + (∑' r : {r : R // r ∉ cut}, row r.val) = fullCorrection :=
    (h.summable.sum_add_tsum_compl (s := cut)).trans h.tsum_eq
  rw [← hs]
  ring

/-- A fixed omitted correction keeps its full signed weight in the
plane complement. In particular the omission can be tested before
restricting to long rows. -/
theorem physicalT3_taggedUVQuartic_correctionComplement_eq_row_add_rest_of_summable
    {R : Type*} [DecidableEq R] (row : R → ℂ) (cut : Finset R) (i : R) (hi : i ∉ cut)
    (h : Summable row) :
    (∑' r : {r : R // r ∉ cut}, row r.val) =
      row i + ∑' r : {r : {r : R // r ∉ cut} // r.val ≠ i}, row r.val.val := by
  let K := {r : R // r ∉ cut}
  let j : K := ⟨i, hi⟩
  have hs : Summable (fun r : K => row r.val) := h.subtype _
  rw [← hs.sum_add_tsum_compl (s := {j})]
  simp only [Finset.sum_singleton]
  have he : ((({j} : Finset K) : Set K)ᶜ) = {r : K | r.val ≠ i} := by
    ext r
    change (r ∉ ({j} : Finset K)) ↔ r.val ≠ i
    rw [Finset.mem_singleton]
    exact not_congr (Subtype.ext_iff)
  rw [he]
  rfl

end TiltedIsing.Impl.RG.Packet3
