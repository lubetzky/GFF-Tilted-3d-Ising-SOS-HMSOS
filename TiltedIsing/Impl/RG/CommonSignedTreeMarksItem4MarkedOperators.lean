-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixOperators

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCarry
import Mathlib.Tactic

/-! # Bounded operators for the canonical marked prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The operator envelope supplied by the linear seeds and summable
bounds on all addressed suffixes of a prescribed pencil. -/
@[expose] def Item4Pencil.MarkedEnvelopeOfSuffixes
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (r c₁ cΓ : ℝ) : Prop :=
    let E := Item4EndpointCoordinates D.p Qin J
    let X := JetKernelTreeFullSpace D.p Qout
    let a : E → Item4Coordinates J := fun x => x.pencil P.activity P.relativeActivity P.ratio
    let u : E → ℕ → JetFlowLocalVector × ℂ := fun x => P.history + (a x).history
    let V : E → JetKernel D.p := fun x => P.V.add (x.endpoint.smul (P.activity : ℂ))
    let g : E → ℕ → JetKernelOneStepPairingData D.p :=
      fun x => D.item4Pair P.history (u x) P.covarianceDirection (a x).1.covariance
    let O : E → ℕ → KernelRoots D.p := fun x j => D.item4AddressedOut (V x) (u x) (g x) j
    (∀ x ∈ ball (0 : E) r, ∀ k < J, ‖(u x (k + 1)).2‖ ≤ 1 / 96 ∧
      Nonempty (JetKernelTreeShellControl (g x (k + 1)) Qout.κ
        (infraredScale D.shell (k + 1)) c₁ cΓ) ∧
      (∑' i, wickJoinedNormAt (D.rem (k + 1) ((O x k).term i))
        Qout.κ Qout.ρ (infraredScale D.shell (k + 1))) < ⊤) →
    (∀ x ∈ ball (0 : E) r, ∀ k : Fin (J + 1), ∀ c : Item4BirthChannel, ∀ i : Item4SeedIx D.loc k.val c,
      ∃ A : E →ₗ[ℂ] JetKernel D.p, ∀ v, A v = (P.seed x v k.val c).term i) →
    (∀ k : Fin (J + 1), ∀ c : Item4BirthChannel, ∀ n : ℕ, k.val + n ≤ J →
      let I := Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) n
      ∃ v w : I → ℝ, Summable v ∧ Summable w ∧ (∀ i : I, 0 ≤ v i ∧ 0 ≤ w i) ∧
        ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i : I,
          let Z : JetKernel D.p := D.item4Propagate (V x) (u x) (g x) k.val (P.seed x d k.val c).term n i
          let t := infraredScale D.shell (k.val + n + 1)
          Z.normAt Qout.κ Qout.ρ t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (k.val + n + 1) Z) Qout.κ Qout.ρ t ≤ ENNReal.ofReal (w i)) →
    ∃ M N : Item4MarkedIx D J → E → E →L[ℂ] X,
      ∃ w : Item4MarkedIx D J → ℝ, Summable w ∧
        ∀ x ∈ ball (0 : E) r, ∀ i : Item4MarkedIx D J,
          (∀ v, (M i x v).val = P.mark x v i ∧ (N i x v).val = D.rem (J + 1) (P.mark x v i)) ∧
          ‖M i x‖ + ‖N i x‖ ≤ w i

/-- On the common ball, the shellwise envelopes and algebraic birth maps
give the operator envelope for all the literal marked addresses. The raw
ordinary siblings are finite at half the working degree weight by field
normalization of the same trimmed ordinary prefix. -/
theorem Item4Pencil.markedEnvelope_of_canonicalSuffixEnvelopes
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (r : ℝ) (hκ : 0 < Qout.κ)
    (hs : Qout.s = infraredScale D.shell (J + 1))
    (hValid : ∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1))
    (c₁ cΓ : ℝ) :
    Item4Pencil.MarkedEnvelopeOfSuffixes (Qin := Qin) (Qout := Qout) (J := J) P r c₁ cΓ := by
  unfold Item4Pencil.MarkedEnvelopeOfSuffixes
  intro E X a u V g O hPrefix hSeed hSuffix
  have eqDepth (k : Fin (J + 1)) : k.val + (J - k.val) = J :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  obtain ⟨w, hw, hw₀, hMass⟩ := P.item4_markedValueEnvelope_of_suffixes (Q := Qin) (J := J) Qout.κ Qout.ρ r hκ.le
    (fun k c => by
      obtain ⟨v, w, hv, hw, hn, hVal⟩ := hSuffix k c (J - k.val) (eqDepth k).le
      exact ⟨v, w, hv, hw, hn, fun x hx d hd i => by
        simpa only [Item4Pencil.mark, eqDepth k] using hVal x hx d hd i⟩)
  apply P.markedEnvelope_of_directionBound (Qin := Qin) (Qout := Qout) r w hw hw₀
  intro x hx i
  rcases i with ⟨k, c, i⟩
  choose A hA using hSeed x hx k c
  let n₀ := J - k.val
  let R (n : ℕ) := (O x (k.val + n)).map (D.rem (k.val + n + 1))
  let H (n : ℕ) : Hist (k.val + n + 1) := fun j => u x j.val
  let F (n : ℕ) (v : E) := D.item4Propagate (V x) (u x) (g x) k.val (fun i => A i v) n
  have hJ : k.val + n₀ = J := eqDepth k
  have hHistory (n : ℕ) (hn : n < n₀) : ‖KernelChart.z (H n)‖ ≤ 1 / 96 :=
    (hPrefix x hx (k.val + n) (by omega)).1
  have hValid' (n : ℕ) (hn : n ≤ n₀) :
      @JetSamplingKernel.Valid D.sampler D.shell (k.val + n + 1) :=
    hValid (k.val + n) (by omega)
  have hShell (n : ℕ) (hn : n < n₀) :
      Nonempty (JetKernelTreeShellControl (g x (k.val + n + 1)) Qout.κ
        (infraredScale D.shell (k.val + n + 1)) c₁ cΓ) :=
    (hPrefix x hx (k.val + n) (by omega)).2.1
  have hOrd (n : ℕ) (hn : n < n₀) :
      let U := D.rootInput (H n) ((R n).insert (D.oldLocal (H n)))
      ∀ j, (U.term j).FiniteAt Qout.κ (Qout.ρ / 2) (infraredScale D.shell (k.val + n + 1)) := by
    intro U j
    let t := infraredScale D.shell (k.val + n + 1)
    have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
    have hM := D.positivePencil_inputNormMass_le_of_joined (H n) (R n) hκ.le Qout.rho_pos.le (hHistory n hn)
    exact (ENNReal.le_tsum (f := fun i => (U.term i).normAt Qout.κ (Qout.ρ / 2) t) j).trans_lt (hM.trans_lt
      (ENNReal.add_lt_top.mpr ⟨D.preparedLocalMass_lt_top (H n) ht (div_nonneg Qout.rho_pos.le (by norm_num)),
        (hPrefix x hx (k.val + n) (by omega)).2.2⟩))
  have hDiv (n : ℕ) (hn : n < n₀) : ‖(1 + KernelChart.z (H n))⁻¹‖ ≤ 2 := by
    let z := KernelChart.z (H n)
    have h := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one] at h
    have hzBound : ‖z‖ ≤ (1 / 96 : ℝ) := hHistory n hn
    have hz : 0 < ‖1 + z‖ := by linarith only [h, hzBound]
    change ‖(1 + z)⁻¹‖ ≤ 2
    rw [norm_inv, inv_le_iff_one_le_mul₀ hz]
    linarith only [h, hzBound]
  have hUnit (n : ℕ) (hn : n ≤ n₀) (v : E) (hv : ‖v‖ ≤ 1)
      (j : Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) n) :
      let s := infraredScale D.shell (k.val + n + 1)
      (F n v j).FiniteAt Qout.κ Qout.ρ s ∧ (D.rem (k.val + n + 1) (F n v j)).FiniteAt Qout.κ Qout.ρ s := by
    intro s
    have hs₀ : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
    obtain ⟨w₀, w₁, _, _, _, hVal⟩ := hSuffix k c n (by omega)
    have he : F n v j = D.item4Propagate (V x) (u x) (g x) k.val (P.seed x v k.val c).term n j :=
      congrArg (fun f => D.item4Propagate (V x) (u x) (g x) k.val f n j) (funext fun l => hA l v)
    rw [he]
    exact ⟨(hVal x hx v hv j).1.trans_lt ENNReal.ofReal_lt_top,
      (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs₀).trans_lt
        ((hVal x hx v hv j).2.trans_lt ENNReal.ofReal_lt_top)⟩
  obtain ⟨L, T, hLT⟩ := D.item4Propagate_linear_of_unitEnvelope (V x) (u x) (g x) k.val n₀ A
    Qout.κ Qout.ρ c₁ cΓ hκ Qout.rho_pos hValid' hShell hOrd hDiv hUnit i
  have hF (v : E) : F n₀ v i = P.mark x v ⟨k, c, i⟩ :=
    congrArg (fun f => D.item4Propagate (V x) (u x) (g x) k.val f n₀ i) (funext fun l => hA l v)
  have hValues (v : E) : L v = P.mark x v ⟨k, c, i⟩ ∧ T v = D.rem (J + 1) (P.mark x v ⟨k, c, i⟩) := by
    refine ⟨(hLT v).1.trans (hF v), ?_⟩
    exact (hLT v).2.trans
      ((congrArg (fun j => D.rem (j + 1) (F n₀ v i)) hJ).trans
        (congrArg (D.rem (J + 1)) (hF v)))
  refine ⟨L, T, hValues, fun v hv => ?_⟩
  rw [(hValues v).1, (hValues v).2, hs]
  exact hMass x hx v hv ⟨k, c, i⟩

end TiltedIsing.Impl.RG.Packet3
