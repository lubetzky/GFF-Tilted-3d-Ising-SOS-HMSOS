-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SignedInduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidTrimDifferential
import Mathlib.Tactic

/-! # Signed birth sums through a finite observation depth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The signed birth reassembly starts at shell zero and uses the previous
fixed-trim identity at each successor. The lifts at every depth are
canonical, with common output weights and relative radii. The shell
controls are evaluated on the moving old-unit covariance of the same
pencil. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem Item4Pencil.item4_signedBirthSums_of_normalReserves_of_valid
    {D : KernelChart} {Qin : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    {κ b R r : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (hr : r ≤ R) :
    let Q (j : ℕ) : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D.shell (j + 1),
      zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
    let L (j : ℕ) : Item4Lift D Qin (Q j) j := P.canonicalLift
    (∀ j ≤ J, P.NormalReserve (L j) R r) →
    (∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin 0) r, ∀ v,
      HasSum (fun i => (L 0).marked i x v) (fderiv ℂ (L 0).action x v)) →
    (∀ j < J, ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin (j + 1)) r,
      ∀ v : Item4EndpointCoordinates D.p Qin (j + 1),
      let a := x.pencil P.activity P.relativeActivity P.ratio
      let b := v.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + a.history
      let ζ := 1 + (u (j + 1)).2
      let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (a.1.covariance (j + 1))
      let dG := rescalePairing (P.covarianceDirection (j + 1)) (b.1.covariance (j + 1))
      ζ ≠ 0 ∧
      ∃ c₁ cΓ d : ℝ, 0 < d ∧ Nonempty (JetKernelTreeShellControl G κ (Q j).s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG κ (Q j).s (d * c₁) (d * cΓ))) →
    ∀ j ≤ J, ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin j) r, ∀ v,
      HasSum (fun i => (L j).marked i x v) (fderiv ℂ (L j).action x v) ∧
      HasSum (fun i => (L j).trimMarked i x v) (fderiv ℂ (L j).remainder x v) := by
  intro Q L hNormal hZero hShell j
  induction j with
  | zero =>
    intro hj x hx v
    have hs := hZero x hx v
    exact ⟨hs, (hNormal 0 hj).hasSum_trimMarked_of_action_of_valid hr hValid hκ hb rfl hx v hs⟩
  | succ j ih =>
    intro hj x hx v
    let f := Item4EndpointCoordinates.prefixCLM (p := D.p) (Q := Qin) (Nat.le_succ j)
    have hfx := Item4EndpointCoordinates.prefixCLM_mem_ball (Nat.le_succ j) hx
    have hj' := Nat.le_of_succ_le hj
    have hPrev := (ih hj' (f x) hfx (f v)).2
    obtain ⟨hζ, c₁, cΓ, d, hd, ⟨S⟩, ⟨T⟩⟩ :=
      hShell j (Nat.lt_of_succ_le hj) x hx v
    have hAct := P.item4_positiveBirthHasSum_of_signedTrim rfl hr
      (hNormal j hj') (hNormal (j + 1) hj) x v hx hζ hd S T hPrev
    exact ⟨hAct, (hNormal (j + 1) hj).hasSum_trimMarked_of_action_of_valid hr hValid hκ hb rfl hx v hAct⟩

end TiltedIsing.Impl.RG.Packet3
