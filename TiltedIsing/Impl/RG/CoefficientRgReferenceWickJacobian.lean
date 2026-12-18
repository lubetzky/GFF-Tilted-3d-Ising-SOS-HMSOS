-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteSymmetry
import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Determinant scaling of the routed reference integrals -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Identical cutoff profiles and outer scales give identical reference lines
at the same adapted momentum, for the same prescribed scalar prefix
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalComplexReferenceShell_eq_of_sameAdaptedCutoff
    (D D₀ : AdaptedInfraredCutoffData)
    (hs : D.shell.dStar = D₀.shell.dStar) (hχ : D.shell.chi = D₀.shell.chi)
    (z : ℕ → ℂ) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells D z true j w (D.A.symm q) =
      criticalComplexShells D₀ z true j w (D₀.A.symm q) := by
  have hcut (k : ℕ) :
      adaptedInfraredCutoff D k (D.A.symm q) = adaptedInfraredCutoff D₀ k (D₀.A.symm q) := by
    unfold adaptedInfraredCutoff infraredScale
    rw [map_smul, map_smul, D.A.apply_symm_apply, D₀.A.apply_symm_apply, hs, hχ]
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true,
    linearDispersion_eq_referenceIsotropicDirac, D.A.apply_symm_apply, D₀.A.apply_symm_apply,
    adaptedInfraredShellCutoff, hcut]

/-- The independent loop lines are the complement of the parent lines.
This counts self and parallel lines with their original Wick multiplicity
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem DiracConnectedIncidence.card_loopLines
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (G : DiracConnectedIncidence V q) :
    Fintype.card {e : Fin q // e ∉ Set.range G.parentLine} = q + 1 - Fintype.card V := by
  classical
  have h := Fintype.card_congr G.treeLoopEquiv
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have hc : Fintype.card {v : V // v ≠ G.root} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (· = G.root), Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.root⟩
  omega

private theorem referenceLoop_integral_comp
    {L : Type*} [Fintype L] (R : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane)
    (f : (L → ReferenceSamplingPlane) → ℂ) :
    (∫ k : L → ReferenceSamplingPlane, f (R ∘ k)) =
      |LinearMap.det R.toLinearEquiv.toLinearMap|⁻¹ ^ Fintype.card L • ∫ k, f k := by
  let E := MeasurableEquiv.piCongrRight
    (fun _ : L => R.toHomeomorph.toMeasurableEquiv)
  let M : (L → ReferenceSamplingPlane) →ₗ[ℝ] (L → ReferenceSamplingPlane) :=
    LinearMap.pi fun i => R.toLinearEquiv.toLinearMap.comp (LinearMap.proj i)
  have hdM : LinearMap.det M = (LinearMap.det R.toLinearEquiv.toLinearMap) ^ Fintype.card L := by
    unfold M
    rw [LinearMap.det_pi]
    simp
  have hd : LinearMap.det R.toLinearEquiv.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero
  have hmap : Measure.map E volume =
      ENNReal.ofReal (|LinearMap.det R.toLinearEquiv.toLinearMap|⁻¹ ^ Fintype.card L) • volume := by
    change Measure.map M volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hdM ▸ pow_ne_zero _ hd),
      hdM, abs_inv, abs_pow, inv_pow]
  change (∫ k, f (E k)) = _
  rw [← integral_map_equiv E f, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- A linear chart change in a signed Wick matching acts on every
independent loop variable of its exact routing. The factor in the
conclusion is the loop Jacobian times the factor from the routed
integrand (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem DiracConnectedIncidence.integral_routeMomenta_scaling_of_product
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (R : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane) (a : V → ReferenceSamplingPlane)
    (B B' : (Fin q → ReferenceSamplingPlane) → ℂ) (c : ℂ)
    (h : ∀ k, B' (R ∘ G.routeMomenta a k) = c * B (G.routeMomenta a k)) :
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    (∫ k : L → ReferenceSamplingPlane, B' (G.routeMomenta (R ∘ a) k)) =
      ((|LinearMap.det R.toLinearEquiv.toLinearMap| ^ (q + 1 - Fintype.card V) : ℝ) : ℂ) *
        c * ∫ k : L → ReferenceSamplingPlane, B (G.routeMomenta a k) := by
  intro L
  let f (k : L → ReferenceSamplingPlane) := B' (G.routeMomenta (R ∘ a) k)
  have hpoint (k : L → ReferenceSamplingPlane) : f (R ∘ k) = c * B (G.routeMomenta a k) := by
    unfold f
    have hmap : G.routeMomenta (R ∘ a) (R ∘ k) = R ∘ G.routeMomenta a k :=
      G.routeMomenta_map R.toLinearEquiv.toAddEquiv.toAddMonoidHom a k
    rw [hmap]
    exact h k
  have hi := referenceLoop_integral_comp R f
  simp only [hpoint, integral_const_mul] at hi
  have hdet : |LinearMap.det R.toLinearEquiv.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero
  have hm : Fintype.card L = q + 1 - Fintype.card V := G.card_loopLines
  rw [hm, Complex.real_smul, inv_pow, Complex.ofReal_inv] at hi
  have hc : ((|LinearMap.det R.toLinearEquiv.toLinearMap| ^
      (q + 1 - Fintype.card V) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hdet)
  change (∫ k, f k) = _
  calc
    (∫ k, f k) = _ * (_⁻¹ * ∫ k, f k) := (mul_inv_cancel_left₀ hc _).symm
    _ = _ := by rw [← hi]; ring

end TiltedIsing.Impl.RG
