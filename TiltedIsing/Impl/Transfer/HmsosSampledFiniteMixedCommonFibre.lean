-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarGauge
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Reindex the signed planar channel on the measured lift fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Lifts of the positions of a specified ordered quotient word. -/
abbrev HmsosSampledShellPositionLifts (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (x : Fin n → Q[Γ]) :=
  {z : Fin n → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}

/-- The jointly lifted occurrence fibre splits into the retained
position lifts and the fast position lifts, both in slot order. -/
@[expose] def hmsosSampledShell_positionLifts_split
    (Γ : AddSubgroup (ℤ × ℤ)) {k n : ℕ} (x : Fin (k + n) → Q[Γ]) :
    HmsosSampledShellPositionLifts Γ x ≃
      HmsosSampledShellPositionLifts Γ (x ∘ Fin.natAdd k) ×
        HmsosSampledShellPositionLifts Γ (x ∘ Fin.castAdd n) where
  toFun z :=
    (⟨z.val ∘ Fin.natAdd k, fun j => z.property (Fin.natAdd k j)⟩,
     ⟨z.val ∘ Fin.castAdd n, fun j => z.property (Fin.castAdd n j)⟩)
  invFun v := ⟨Fin.append v.2.val v.1.val, fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left, Function.comp_apply] using v.2.property i
    · simpa only [Fin.append_right, Function.comp_apply] using v.1.property i⟩
  left_inv z := by
    apply Subtype.ext
    exact funext (Fin.addCases_castAdd_natAdd z.val)
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      exact funext (Fin.append_right v.2.val v.1.val)
    · apply Subtype.ext
      exact funext (Fin.append_left v.2.val v.1.val)

set_option backward.isDefEq.respectTransparency false in
/-- The signed planar term of one lifted BBF history equals the
iterated sum with the retained phase outside the fast-position
contraction. The joint fibre on the left is the same occurrence fibre
used for the principal part of the measured channel. This identity
uses the actual shell covariance and retains the history sign
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarChannel_tsum_eq_on_commonFibre
    (Γ : AddSubgroup (ℤ × ℤ))
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let e := hmsosSampledShell_positionLifts_split Γ x
    let phase (l : JetLeg) (z : ℤ × ℤ) :=
      (if l.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1))⁻¹
        else τ (infraredLabelFlavor l.1)) z
    let C := (sourceRGShellPairing D g).value
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) * C l v
    let gauged (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
        (z : Fin (a.words i).length → ℤ × ℤ) :=
      (∏ j, phase (l j) (z j)) * K i l z
    let coeff (p : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
        (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
          (Fin (a.words i).length → ℤ × ℤ) → ℂ)
        (z : HmsosSampledShellPositionLifts Γ x) :=
      let u j := (α j, z.val j)
      jetKernelOneStepInputProduct a V u *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance p (u ∘ Fin.castAdd n))
          h.1.val h.2.val
    Summable (fun z => ‖coeff G gauged z‖) →
    (∑' z, coeff G gauged z) =
      ∑' out : HmsosSampledShellPositionLifts Γ (x ∘ Fin.natAdd (q + q)),
        (∏ j : Fin n, phase (α (Fin.natAdd (q + q) j)) (out.val j)) *
          ∑' fast : HmsosSampledShellPositionLifts Γ (x ∘ Fin.castAdd n),
            coeff C K (e.symm (out, fast)) := by
  intro e phase C G gauged coeff hs
  have hsum := (e.symm.summable_iff.mpr hs.of_norm).tsum_prod
  simp only [Function.comp_apply] at hsum
  rw [← e.symm.tsum_eq (coeff G gauged), hsum]
  apply tsum_congr
  intro out
  rw [← tsum_mul_left]
  apply tsum_congr
  intro fast
  have hgauge := hmsosSampledShell_planarChannel_gauge_eq D g τ a h
    (fun j => (α j, (e.symm (out, fast)).val j)) K
  change coeff G gauged (e.symm (out, fast)) =
    (∏ j : Fin n, phase (α (Fin.natAdd (q + q) j))
      ((e.symm (out, fast)).val (Fin.natAdd (q + q) j))) *
        coeff C K (e.symm (out, fast)) at hgauge
  have hpos (j : Fin n) : (e.symm (out, fast)).val (Fin.natAdd (q + q) j) = out.val j :=
    congrArg (fun p => p.1.val j) (e.apply_symm_apply (out, fast))
  simpa only [hpos] using hgauge

end TiltedIsing.Impl.Transfer

end
