-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceOrientedSampling
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.CoefficientRgReferenceSamplingMargin
import TiltedIsing.Impl.RG.CriticalFlowReferenceWickValence
import Mathlib.Tactic

/-! # Poisson replacement on the labelled Wick occurrence carrier -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Poisson replacement for one connected signed Wick matching with
flavor-compatible endpoint labels and a fixed site at vertex zero.
The degree bound is on the original local input words. The determinant
sign and every external Taylor weight pass through the comparison
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceMatching_tsum_eq_continuum_of_localWords
    (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (k : ℕ) (hz : ‖z k‖ < 1)
    {n q t : ℕ} (A : GaussianOccurrenceFamily (Fin (n + 2)) (q + q + t))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (black white : Fin q → JetMultiIndex)
    (a : ℂ) (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hdegree : ∀ v, (A.words v).length ≤ 4) :
    let root := finSuccEquiv (n + 1)
    let D' := referenceLatticeOriented D
    let v e := referenceLatticeOrientedFlavor D (w e)
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let line e := coefficientRgComplexReferenceWickGraphLine D' hdet z
      (root (A.blackVertex (σ e))) (root (A.whiteVertex e)) k (v e) (black (σ e)) (white e) hz
    (∑' x : Fin (n + 1) → Fin 2 → ℤ,
      let atSite := fun v : Fin (n + 2) => (root v).elim (0 : ℤ × ℤ) (fun i => (x i 0, x i 1))
      let ξ : Fin (q + q) → JetLeg × (ℤ × ℤ) := Fin.append
        (fun i => ((jetBlackLabel (w (σ.symm i)), black i), atSite (A.blackVertex i)))
        (fun i => ((jetWhiteLabel (w i), white i), atSite (A.whiteVertex i)))
      (a * gaussianMomentCoefficient
        (jetKernelOneStepCovariance (sourceRGShellPairing D (criticalComplexShells D z true k)).value ξ) σ) *
        ∏ i, referenceVertexJetWeight (jets i) (referenceLatticePoint (x i))) =
    ∫ x, ((a * (Equiv.Perm.sign σ : ℤ)) * ∏ e, (line e).amplitude x) *
      ∏ i, referenceVertexJetWeight (jets i) (x i) := by
  classical
  intro root D' v hdet line
  have hconn : ReferenceSamplingGraphLine.RootedConnected line := by
    intro i
    let G := diracWickContractionGraph A.blackVertex A.whiteVertex σ
    have h : G.Reachable 0 i.succ := by
      change G.reachableSetoid.r 0 i.succ
      rw [show G.reachableSetoid = ⊤ from hc]
      trivial
    have hpath := (G.reachable_iff_reflTransGen 0 i.succ).mp h
    let adj (u v : Option (Fin (n + 1))) :=
      ∃ e, ((line e).tail = u ∧ (line e).head = v) ∨
        ((line e).tail = v ∧ (line e).head = u)
    have hmap : G.Adj ≤ Function.onFun adj root := by
      intro u v h
      obtain ⟨_, e, he⟩ := h
      exact ⟨e, he.imp (fun h => ⟨congrArg root h.1, congrArg root h.2⟩)
        (fun h => ⟨congrArg root h.1, congrArg root h.2⟩)⟩
    have h := Relation.ReflTransGen.lift root hmap 0 i.succ hpath
    simpa only [Function.onFun, root, finSuccEquiv_zero, finSuccEquiv_succ, adj] using h
  have hdeg (i : Fin (n + 1)) :
      ∃ S : Finset (Fin q), (∀ e, e ∈ S ↔ (line e).Incident i) ∧ S.card ≤ 4 := by
    let S := Finset.univ.filter (fun e =>
      (A.blackVertex (σ e) = i.succ ∧ A.whiteVertex e ≠ i.succ) ∨
      (A.whiteVertex e = i.succ ∧ A.blackVertex (σ e) ≠ i.succ))
    refine ⟨S, ?_, ?_⟩
    · intro e
      simp [S, line, root, ReferenceSamplingGraphLine.Incident,
        coefficientRgComplexReferenceWickGraphLine]
    · have hcard := (A.wickIncident_card_le_wordLength σ.symm i.succ).trans (hdegree i.succ)
      refine (le_of_eq ?_).trans hcard
      refine Finset.card_bij (fun e _ => σ e) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro e he
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] using he
      · intro e he
        exact ⟨σ.symm e, by
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            using he, σ.apply_symm_apply e⟩
  refine Eq.trans (tsum_congr fun x => ?_)
    (coefficientRgComplexReferenceWickGraph_tsum_eq_continuum_of_connected D' hdet z
      (fun e => root (A.blackVertex (σ e))) (fun e => root (A.whiteVertex e))
      (fun _ => k) v (fun e => black (σ e)) white (fun _ => hz)
      (a * (Equiv.Perm.sign σ : ℤ)) jets
      (coefficientRgReferenceSamplingMargin_of_adaptedCutoff D' hdet) hconn hdeg)
  dsimp only [gaussianMomentCoefficient]
  rw [← mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro e _
  simp only [jetKernelOneStepCovariance, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply, sourceRGShellPairing, jetKernelOneStepShellPairingData]
  rw [← coefficientRgComplexReferenceWickGraphLine_amplitude_lattice D' hdet z
    (root (A.blackVertex (σ e))) (root (A.whiteVertex e)) k (v e) (black (σ e)) (white e) hz x,
    coefficientRgComplexReferenceWickGraphLine_oriented_amplitude_lattice D z
      (root (A.blackVertex (σ e))) (root (A.whiteVertex e)) k (w e) (black (σ e)) (white e) hz x]
  generalize w e = v
  fin_cases v <;> norm_num [jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel,
    infraredLabelFlavor]

end TiltedIsing.Impl.RG
