-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledQuarticReadout
import all TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import Mathlib.Tactic

/-! # The signed quartic preparation of the bare plaquette -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem onsiteQuartic_wordSymbol_torus (γ : Fin 4 → Fin 4)
    (p : FreeMomenta 3) (x : Position) :
    wordSymbol (fun i => planeFieldAt (x, i)) γ (torusConservingMomenta γ p) =
      localQuarticSymbol 1 γ (torusConservingMomenta γ p) := by
  classical
  let k := torusConservingMomenta γ p
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if γ j = i then 1 else 0
  have hm : wordSymbol (fun i => planeFieldAt (x, i)) γ k =
      (∏ j, positionCharacter (-k j) x) * M.det := by
    unfold wordSymbol
    rw [← Matrix.det_mul_row]
    congr 1
    ext i j
    simp only [Matrix.of_apply, fieldSymbol_at, M,
      show (i = γ j) ↔ γ j = i from eq_comm]
    split_ifs <;> simp
  change wordSymbol _ γ k = (1 : ℂ) * M.det
  rw [hm, one_mul]
  by_cases hi : Function.Injective γ
  · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective γ hi.bijective_of_finite
    have hphase : (∏ i, fermiPhase (γ i) x) = 1 := by
      change (∏ i, fermiPhase (σ i) x) = 1
      rw [Equiv.prod_comp σ (fun i => fermiPhase i x), fermiPhase_product]
    have hp := torusConserving_translationFactor γ p x
    rw [Finset.prod_mul_distrib, hphase, one_mul] at hp
    rw [hp, one_mul]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hi
    have hdet : M.det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro u
      simp [M, hij]
    rw [hdet, mul_zero]

private theorem prepareWord_quartic_symbol_eq_sub_onsite
    (D : InfraredShellData) (l : ℕ) (z : ℝ) (M : PlaneGroupedMonomial 1)
    (γ : Fin 4 → Fin 4) (p : FreeMomenta 3) :
    let k := torusConservingMomenta γ p
    (prepareWord z ⟨1, M⟩).symbol 1 γ k =
      rescaleEven z 1 * M.weight *
        (wordSymbol M.field γ k - wordSymbol M.field id 0 * localQuarticSymbol 1 γ k) := by
  classical
  intro k
  let R := wordSymbolMap γ k
  let S := Fintype.piFinset fun i => (M.field i).support
  let C := ∑ v ∈ S, preparedParentCollapsedQuarticWeight z M v
  have hresponse : (prepareWord z ⟨1, M⟩).symbol 1 γ k =
      (prepareWord z ⟨1, M⟩).response 1 R.toMultilinearMap := rfl
  have hordered := preparedParentInheritedQuartic_response_ordered z M R
  change (prepareWord z ⟨1, M⟩).response 1 R.toMultilinearMap = _ at hordered
  rw [hresponse, hordered]
  have hpoint (x : Position) : R (fun i => planeFieldAt (x, i)) = localQuarticSymbol 1 γ k :=
    onsiteQuartic_wordSymbol_torus γ p x
  simp only [hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ v ∈ S, preparedParentResolvedQuarticWeight z M v *
      R (fun i => planeFieldAt (v i))) - C * localQuarticSymbol 1 γ k = _
  have hw := word_eq_sum_points R.toMultilinearMap M.field
  change wordSymbol M.field γ k =
    ∑ v ∈ S, (∏ i, M.field i (v i)) * R (fun i => planeFieldAt (v i)) at hw
  have hraw :
      (∑ v ∈ S, preparedParentResolvedQuarticWeight z M v *
        R (fun i => planeFieldAt (v i))) = rescaleEven z 1 * M.weight * wordSymbol M.field γ k := by
    rw [hw, Finset.mul_sum]
    simp only [preparedParentResolvedQuarticWeight, mul_assoc]
  have hc : C = rescaleEven z 1 * M.weight * wordSymbol M.field id 0 := by
    unfold C S
    rw [preparedParentCollapsedQuarticWeight_sum_eq_sampled D l,
      preparedParentSampledQuartic_det_zeroMode]
    ring
  rw [hraw, hc, mul_sub, mul_assoc (rescaleEven z 1 * M.weight)]

/-- In the actual bare plaquette's quartic preparation the collapsed
weight is the native bare quartic with one field normalization. The
test can have any ordered Majorana colours. -/
theorem printedPreparedBarePlaquette_quartic_symbol (D : InfraredShellData)
    (a z : ℝ) (γ : Fin 4 → Fin 4) (p : FreeMomenta 3) :
    let e : BareEndpoint := .plaquette
    let k := torusConservingMomenta γ p
    TreeWords.symbol ((e.words a 0).flatMap (prepareWord z)) 1 γ k =
      rescaleEven z 1 * (TreeWords.symbol (e.words a 0) 1 γ k -
        (bareCoordinate a : ℂ) * localQuarticSymbol 1 γ k) := by
  intro e k
  let M : PlaneGroupedMonomial 1 :=
    ⟨e.activity a, fun i => bareFieldAt (e.sites i)⟩
  have hword : e.words a 0 = [⟨1, M⟩] := by
    simp [e, M, BareEndpoint.words, BareEndpoint.degree]
  rw [hword]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [prepareWord_quartic_symbol_eq_sub_onsite D 1]
  have hmatrix : (Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (M.field i)) =
      Matrix.of fun i γ : Fin 4 => constantSiteVector (0 + plaquetteOffset i) γ := by
    ext i γ
    simp [Matrix.of_apply, M, e, BareEndpoint.sites, fieldSymbol_bareFieldAt,
      constantSiteVector, positionCharacter]
  have hdet : wordSymbol M.field id 0 = -16 := by
    change (Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (M.field i)).det = _
    rw [hmatrix, bare_plaquette_det]
  have hc : M.weight * (-16 : ℂ) = (bareCoordinate a : ℂ) := by
    simp only [M, e, BareEndpoint.activity, bareCoordinate, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  rw [show TreeWords.symbol [⟨1, M⟩] 1 γ k = M.weight * wordSymbol M.field γ k by
    simp [TreeWords.symbol]]
  change rescaleEven z 1 * M.weight * (wordSymbol M.field γ k -
    wordSymbol M.field id 0 * localQuarticSymbol 1 γ k) =
    rescaleEven z 1 * (M.weight * wordSymbol M.field γ k -
      (bareCoordinate a : ℂ) * localQuarticSymbol 1 γ k)
  rw [hdet, ← hc]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
