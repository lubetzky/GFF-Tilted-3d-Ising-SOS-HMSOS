-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarReserve
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import TiltedIsing.Impl.RG.JetKernelOneStepCovariance
import Mathlib.Tactic

/-! # The signed planar output phase of a complete lifted channel -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped BigOperators

/-- On a complete lifted shell word the source-independent leg phases
of the child kernels cancel against the gauge factors of its contracted
slots. This uses the actual flavour-diagonal shell covariance and the
same BBF sign on both sides. Only the periodization phase on the
retained word survives, including repeated field labels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarChannel_gauge_eq
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let phase (l : JetLeg × (ℤ × ℤ)) :=
      (if l.1.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1.1))⁻¹
        else τ (infraredLabelFlavor l.1.1)) l.2
    let C := jetKernelOneStepCovariance (sourceRGShellPairing D g).value
      (fun j => z (Fin.castAdd n j))
    let G := jetKernelOneStepCovariance (fun l v =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) * (sourceRGShellPairing D g).value l v)
      (fun j => z (Fin.castAdd n j))
    let gauged (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      (∏ j, phase (α j, x j)) * K i α x
    jetKernelOneStepInputProduct a gauged z * renormalizedVertexBBFChannel a G h.1.val h.2.val =
      (∏ j : Fin n, phase (z (Fin.natAdd (q + q) j))) *
        (jetKernelOneStepInputProduct a K z * renormalizedVertexBBFChannel a C h.1.val h.2.val) := by
  classical
  intro phase C G gauged
  let b (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
  let w (j : Fin q) := z (Fin.castAdd n (Fin.natAdd q j))
  let u (i : Fin q) := (phase (b i))⁻¹
  let v (j : Fin q) := (phase (w j))⁻¹
  have hphase (l : JetLeg × (ℤ × ℤ)) : phase l ≠ 0 := by
    dsimp only [phase]
    split_ifs
    · rw [AddChar.inv_apply']
      exact inv_ne_zero ((τ _).val_isUnit _).ne_zero
    · exact ((τ _).val_isUnit _).ne_zero
  have hG : G = fun i j => u i * v j * C i j := by
    ext i j
    change τ (infraredLabelFlavor (b i).1.1) ((b i).2 - (w j).2) *
        (sourceRGShellPairing D g).value (b i) (w j) =
      u i * v j * (sourceRGShellPairing D g).value (b i) (w j)
    by_cases hval : (sourceRGShellPairing D g).value (b i) (w j) = 0
    · simp only [hval, mul_zero]
    · have hcol : (b i).1.1.val % 2 = 0 ∧ (w j).1.1.val % 2 = 1 ∧
          infraredLabelFlavor (b i).1.1 = infraredLabelFlavor (w j).1.1 := by
        by_contra hcol
        exact hval (by
          simp only [sourceRGShellPairing, jetKernelOneStepShellPairingData,
            jetKernelOneStepShellPairing, ite_eq_right hcol])
      have hw : ¬ (w j).1.1.val % 2 = 0 := by omega
      simp only [u, v, phase, ite_eq_left hcol.1, ite_eq_right hw, AddChar.inv_apply',
        inv_inv, hcol.2.2, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  have hscale := sourceShellHistoryValue_row_column h.1.val a.blackVertex a.whiteVertex
    h.2.val C u v
  rw [← hG] at hscale
  have hchannel (M : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexBBFChannel a M h.1.val h.2.val =
        sourceRGWickHistorySign a h *
          sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val M := by
    unfold renormalizedVertexBBFChannel sourceRGWickHistorySign sourceShellHistoryValue
    ac_rfl
  have hK : jetKernelOneStepInputProduct a gauged z =
      (((∏ i, phase (b i)) * ∏ j, phase (w j)) *
        ∏ j : Fin n, phase (z (Fin.natAdd (q + q) j))) *
          jetKernelOneStepInputProduct a K z := by
    simp only [jetKernelOneStepInputProduct, gauged, Finset.prod_mul_distrib]
    have hprod : (∏ i, ∏ j : Fin (a.words i).length, phase (z ((a.words i).get j))) =
        ((∏ i, phase (b i)) * ∏ j, phase (w j)) *
          ∏ j : Fin n, phase (z (Fin.natAdd (q + q) j)) := by
      calc
        _ = ∏ j, phase (z j) := jetKernelOneStep_prod_occurrences a (fun j => phase (z j))
        _ = _ := by simp only [Fin.prod_univ_add, b, w]
    exact congrArg (· * jetKernelOneStepInputProduct a K z) hprod
  rw [hK, hchannel G, hchannel C, hscale]
  let P := ∏ i, phase (b i)
  let Q := ∏ j, phase (w j)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hphase (b i))
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hphase (w j))
  simp only [u, v, Finset.prod_inv_distrib]
  change (P * Q * _ * _) * (_ * ((P⁻¹ * Q⁻¹) * _)) = _
  field_simp

end TiltedIsing.Impl.Transfer

end
