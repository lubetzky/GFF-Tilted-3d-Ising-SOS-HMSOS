-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchOrderedResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchFourierPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchResponse
import Mathlib.Tactic

/-! # Prepared placement comparison at a fixed retained embedding -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem branchAlternatization_smul {n : ℕ} (a : ℂ)
    (R : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ) :
    (a • R).alternatization = a • R.alternatization := by
  classical
  apply AlternatingMap.ext
  intro V
  simp only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => smul_comm (Equiv.Perm.sign σ) a _

/-- For one retained embedding, integrate the child translation and
compare the signed alternating tests of two prepared placement
families. The pointwise outgoing momentum is fixed throughout. -/
theorem printedBranchOrderedPreparedFibre_hasSum_of_conserving {s d j : ℕ}
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (D : PlaneWickDatum (s + 2) d)
    (r : Fin (s + 2)) (v : {b : PlaneSlot D.degree // b.1 ≠ r} → Leg)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (j + 2))
    {ι : Type} [Countable ι] {w : ι → ℝ} {P Q : Position → ι → TreeWords} {N : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k) :
    let m := D.degree r
    let T (u : Fin (2 * (m + 1)) → Leg) :=
      parentOrderedSymbol (dressedLine (j + 1) z)
        (fun b => planeFieldAt (secondParentInsertPointChild r
          (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0) u b)) D.external γ k
    ∃ R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ,
      (∀ V, HasSum (fun x : Position => secondChildTranslationMultilinear m T x V) (R V)) ∧
      ∃ b : ℂ,
        HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) m
          R.alternatization.toMultilinearMap) b ∧
        HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) m
          R.alternatization.toMultilinearMap) b := by
  classical
  intro m T
  obtain ⟨E, e, l, K, g, hK, hg, hSupport, hSum⟩ :=
    printedBranchOrderedResponse_hasSum_fourierMaps (J := j + 1) (by omega)
      z hz D r v γ k hk
  let U := {b : PlaneSlot D.degree // b.1 = r}
  let I := Fin (pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)).length
  let σ (c : U → Fin 4) (i : I) : Equiv.Perm (Fin (2 * (m + 1))) := (e c i).trans E.symm
  let R (c : U → Fin 4) (i : I) :=
    let a := c ∘ e c i
    let W := torusConservingMomenta a ∘ K c i
    printedBranchFourierResponse volume a W ((printedBranchConservingTuple_measurable a).comp (hK c i))
      (g c i) (hg c i)
  let S (c : U → Fin 4) (i : I) := (R c i).domDomCongr (σ c i)
  let V := planeExternalSign D • ∑ c : U → Fin 4, ∑ i : I, S c i
  have hV (F : Fin (2 * (m + 1)) → PlaneField) :
      V F = planeExternalSign D * ∑ c : U → Fin 4, ∑ i : I, S c i F := by
    simp only [V, smul_apply, smul_eq_mul, sum_apply]
  refine ⟨V, fun F => hV F ▸ hSum F, ?_⟩
  have hSlice (c : U → Fin 4) (i : I) : ∃ b : ℂ,
      HasSum (fun p => TreeWords.response ((P 0 p).flatMap (prepareWord z)) m
        (S c i).alternatization.toMultilinearMap) b ∧
      HasSum (fun p => TreeWords.response ((Q 0 p).flatMap (prepareWord z)) m
        (S c i).alternatization.toMultilinearMap) b :=
    printedPreparedBranch_permutedFourierResponse_hasSum_of_conserving volume
      hP hQ hw Echart z hEq m (c ∘ e c i) (K c i) (hK c i) (g c i) (hg c i) (hSupport c i) (σ c i)
  choose b hLeft hRight using hSlice
  let A (c : U → Fin 4) (i : I) := (S c i).alternatization.toMultilinearMap
  have hAlt : V.alternatization.toMultilinearMap =
      ∑ c : U → Fin 4, ∑ i : I, (planeExternalSign D) • A c i := by
    apply MultilinearMap.ext
    intro F
    simp only [V, branchAlternatization_smul, map_sum, AlternatingMap.coe_multilinearMap,
      sum_apply, smul_apply, A, Finset.smul_sum]
  have heval (W : TreeWords) :
      W.response m V.alternatization.toMultilinearMap =
        ∑ c : U → Fin 4, ∑ i : I, planeExternalSign D * W.response m (A c i) := by
    rw [hAlt]
    calc
      _ = ∑ c : U → Fin 4, W.response m
          (∑ i : I, planeExternalSign D • A c i :
            MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) := by
        simpa only [one_mul, one_smul] using
          branch_response_sum (Finset.univ : Finset (U → Fin 4)) (fun _ => (1 : ℂ))
            (fun c => ∑ i : I, planeExternalSign D • A c i) W
      _ = _ := Finset.sum_congr rfl (fun c _ => branch_response_sum (Finset.univ : Finset I)
        (fun _ => planeExternalSign D) (A c) W)
  refine ⟨∑ c : U → Fin 4, ∑ i : I, planeExternalSign D * b c i, ?_, ?_⟩
  · exact (hasSum_sum (s := Finset.univ) (fun c _ =>
      hasSum_sum (s := Finset.univ) (fun i _ => (hLeft c i).mul_left (planeExternalSign D)))).congr_fun
        (fun p => heval _)
  · exact (hasSum_sum (s := Finset.univ) (fun c _ =>
      hasSum_sum (s := Finset.univ) (fun i _ => (hRight c i).mul_left (planeExternalSign D)))).congr_fun
        (fun p => heval _)

end TiltedIsing.Impl.Reference.GMT17Printed
