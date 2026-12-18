-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFullCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopBranchClass
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshChildClass
import Mathlib.Tactic

/-! # From a signed incoming fibre to the signed positive-shell contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The first clause of fibre transport at one receiver, on its actual
inherited addresses. -/
@[expose] def PrintedPreparedSignedIncoming {j : ℕ}
    (D : InfraredShellData) (a z : ℝ) (s : ShellHistory j)
    (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j) : Prop :=
  ∀ (τ : ShellTree j) (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))),
    HasSum (fun i : {i : R.Ix // child i = τ} =>
      (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a j s 0 p).flatMap (prepareWord z)) d γ))

/-- The actual inserted families and the sampled children agree on the
closed incoming plateau. The chart norm controls the inherited address
sums; the singleton fresh address uses the two-start quartic identity. -/
theorem printedPreparedIncoming_lowEquivalent_of_signedFibre {j : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    (hc : ∀ τ : ShellTree j, PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (hSigned : PrintedPreparedSignedIncoming D a z s R child) :
    let U := R.insert (preparedParentPrintedQuarticKernel D (j + 1) w)
    (∑' v, (U.term v).normAt κ b t) < ⊤ →
    ∀ τ : Unit ⊕ ShellTree j,
      (JetKernel.tsum (fun v : {v : U.Ix // v.map id child = τ} => U.term v.val)).LowEquivalent
        (chartCellSamplingRadius D (j + 1))
        (printedPreparedSampledChildKernel D a j s w z τ) := by
  intro U hm τ
  rcases τ with ⟨⟩ | τ
  · let I := {v : U.Ix // v.map id child = Sum.inl ()}
    let o : I := ⟨.inl (), rfl⟩
    have hsub (i : I) : i = o := by
      rcases i with ⟨⟨⟩ | i, h⟩
      · rfl
      · cases h
    have he : JetKernel.tsum (fun v : I => U.term v.val) =
        preparedParentPrintedQuarticKernel D (j + 1) w := by
      apply JetKernel.ext_value
      funext n α x
      change (∑' v : I, (U.term v.val).value n α x) = (U.term o.val).value n α x
      exact (hasSum_single o fun v hv => False.elim (hv (hsub v))).tsum_eq
    rw [he]
    exact printedPreparedFresh_lowEquivalent_sampled D a j s hZ hD w z
  · let I := {v : U.Ix // v.map id child = Sum.inr τ}
    let J := {i : R.Ix // child i = τ}
    let e : I ≃ J := inheritedInsertFibreEquiv child τ
    have he : JetKernel.tsum (fun v : I => U.term v.val) =
        JetKernel.tsum (fun v : J => R.term v.val) := by
      apply JetKernel.ext_value
      funext n α x
      change (∑' v : I, (U.term v.val).value n α x) = ∑' v : J, (R.term v.val).value n α x
      refine (tsum_congr ?_).trans (e.tsum_eq (fun v => (R.term v.val).value n α x))
      rintro ⟨v | v, hv⟩
      · cases hv
      · rfl
    have hterm (i : J) : (R.term i.val).normAt κ b t = (U.term (e.symm i).val).normAt κ b t := rfl
    have hmass : (∑' v : J, (R.term v.val).normAt κ b t) < ⊤ := by
      simp_rw [hterm]
      exact (ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective.comp e.symm.injective) _).trans_lt hm
    rw [he]
    exact printedPreparedInherited_lowEquivalent_of_signedFibre D a w z s hZ hD τ
      (hc τ) (fun i : J => R.term i.val) hκ hb ht hmass (hSigned τ)

/-- A guarded mixed branch on the actual chart addresses has the
printed signed value, once its predecessor has the prepared fibre
identity. All substitutions are on the closed incoming plateau. -/
theorem printedPreparedOutputBranch_hasSum_of_signedIncoming {j k : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hinit : s 0 = (bareCoordinate a, 0)) (hguard : ∀ i, |(s i).2| ≤ 1 / 96)
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (R : KernelRoots chartCellFermi) (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (child : R.Ix → ShellTree j) (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hSigned : PrintedPreparedSignedIncoming D a (s (Fin.last (j + 1))).2
      (s ∘ Fin.castSucc) R child)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let U := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1)
    let O := U.contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
    HasSum (fun v : {v : O.Ix // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)} =>
      (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) *
        preparedParentSampledForestFibre D a j s d q (.inr (.inr ⟨k, trees⟩))) := by
  intro U O hMass
  let past := s ∘ Fin.castSucc
  let here := s (Fin.last (j + 1))
  have hz : ‖(here.2 : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hguard _).trans_lt (by norm_num)
  have hFull := printedPreparedSampledChild_fullCoefficient D a j past hinit
    (fun i => hguard i.castSucc) here.1 here.2
  have H := printedPreparedIncoming_lowEquivalent_of_signedFibre D a here.1 here.2 past
    (fun i => hZ i.castSucc) (fun i => hD i.castSucc) R child
    (by rw [hκ]) Q.rho_pos Q.scale_pos (fun τ => hFull (.inr τ)) hSigned
    (hMass.trans_lt ENNReal.ofReal_lt_top)
  exact printedPreparedOutputBranch_hasSum_printed_of_preparedClasses D a s hZ hD hz R Q S hκ
    hreserve x hx hsmall child trees (fun i => hFull (trees i)) d q hMass (fun i => H (trees i))

/-- One guarded contraction has the signed value on every outgoing
tag. The predecessor fibre supplies both the unary carry test and the
whole-plateau class used for every fast substitution. -/
theorem printedPreparedOutput_hasSum_of_signedIncoming {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hinit : s 0 = (bareCoordinate a, 0)) (hguard : ∀ i, |(s i).2| ≤ 1 / 96)
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (R : KernelRoots chartCellFermi) (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : Q.κ = 0)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (child : R.Ix → ShellTree j)
    (hSigned : PrintedPreparedSignedIncoming D a (s (Fin.last (j + 1))).2
      (s ∘ Fin.castSucc) R child) :
    let U := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1)
    let O := U.contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
    ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d),
      let tag : Unit ⊕ ShellTree (j + 1) := τ.map (fun _ => ()) id
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree child v = tag} =>
        (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a j s d q τ) := by
  intro U O hMass d q τ tag
  let past := s ∘ Fin.castSucc
  let here := s (Fin.last (j + 1))
  have hhalf : ‖(here.2 : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hguard _).trans (by norm_num)
  have hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1 :=
    hhalf.trans_lt (by norm_num)
  rcases τ with htrivial | τ
  · rcases htrivial with ⟨hd⟩
    subst d
    exact printedPreparedOutputTree_fresh_hasSum D a j s hhalf R child q
  · rcases τ with τ | ⟨k, trees⟩
    · let I := {i : R.Ix // child i = τ}
      let e : I → U.Ix := fun i => Sum.inr i.val
      have he : Function.Injective e := fun i k hik => Subtype.ext (Sum.inr.inj hik)
      have hm : (∑' i : I, (R.term i.val).normAt 0 Q.ρ Q.s) < ⊤ := by
        rw [← hκ]
        exact (ENNReal.tsum_comp_le_tsum_of_injective he _).trans_lt
          (hMass.trans_lt ENNReal.ofReal_lt_top)
      have hf := printedPreparedSampledChild_fullCoefficient D a j past hinit
        (fun i => hguard i.castSucc) here.1 here.2 (.inr τ)
      have hCL := printedPreparedInherited_lowEquivalent_of_signedFibre D a here.1 here.2 past
        (fun i => hZ i.castSucc) (fun i => hD i.castSucc) τ hf (fun i : I => R.term i.val)
        le_rfl Q.rho_pos Q.scale_pos hm (hSigned τ)
      have S₀ : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
          (preparedParentCellFiniteHistory s)) 0 Q.s c₁ cΓ := hκ ▸ S
      exact printedPreparedOutputUnary_hasSum_printed_of_preparedClass D a s τ R child hZ hD hz
        hf Q.ρ Q.s Q.rho_pos Q.scale_pos S₀ hreserve hm hCL d q (hSigned τ d q.atPreviousPositive)
    · exact printedPreparedOutputBranch_hasSum_of_signedIncoming D a s hinit hguard hZ hD
        R Q S hκ hreserve x hx hsmall child trees hSigned d q hMass

end TiltedIsing.Impl.Reference.GMT17Printed
