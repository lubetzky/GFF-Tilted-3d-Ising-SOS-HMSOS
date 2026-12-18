-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshAddress
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingShellOneFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import Mathlib.Tactic

/-! # Unary addresses in the outgoing prepared printed fibres -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The tag of a contracted receiving address retains the ordered children.
Both inherited unary terms have the same tag, while the fresh fast unary
terms belong to the standalone local quartic. -/
@[expose] def printedPreparedOutputTree {j : ℕ} {I : Type}
    (child : I → ShellTree j) : ContractIx (Unit ⊕ I) → Unit ⊕ ShellTree (j + 1)
  | .inl (.inl _) | .inr (.inl (_, .inl _)) => .inl ()
  | .inl (.inr i) | .inr (.inl (_, .inr i)) => .inr (.inl (child i))
  | .inr (.inr ⟨k, _, c⟩) => .inr (.inr ⟨k, fun i => (c i).map id child⟩)

private theorem receivingSamplingRadius_succ_le (D : InfraredShellData)
    (l : ℕ) (hl : 1 ≤ l) :
    chartCellSamplingRadius D (l + 1) ≤ chartCellSamplingRadius D l := by
  unfold chartCellSamplingRadius
  rw [infraredScale_succ D l, max_eq_left hl, max_eq_left (by omega : 1 ≤ l + 1), pow_succ]
  apply max_le_max
  · linarith [show 0 < infraredScale D l from div_pos D.dStar.property (by positivity)]
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [show 0 < (2 : ℝ) ^ l by positivity])

/-- The complete standalone tag of the actual contracted family has
the normalized printed value. The carry occurs once and the signed
fast-unary contribution at each other address is zero. -/
theorem printedPreparedOutputTree_fresh_hasSum (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ ≤ 1 / 2)
    (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    (q : Probe (j + 2) 4) :
    let K := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let O := (R.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inl ()} =>
      (O.term i.val).lowForm 2 (preparedParentCellProbe D q))
      (printedPreparedFibreFactor 4 * preparedParentSampledForestFibre D a j s 1 q (GN.trivial j)) := by
  classical
  intro K O
  let zero : {i : O.Ix // printedPreparedOutputTree child i = .inl ()} := ⟨.inl (.inl ()), rfl⟩
  have hzero (i : {i : O.Ix // printedPreparedOutputTree child i = .inl ()}) (hi : i ≠ zero) :
      (O.term i.val).lowForm 2 (preparedParentCellProbe D q) = 0 := by
    rcases i with ⟨i, ht⟩
    rcases i with (u | u) | ⟨t, u | u⟩ | ⟨k, t, u⟩
    · cases u
      exact False.elim (hi (Subtype.ext rfl))
    · cases ht
    · cases u
      exact printedPreparedFreshSelf_contract_lowForm_eq_zero D (j + 1) (by omega)
        (preparedParentCellFiniteHistory s) hz _ R t 1 q
    · cases ht
    · cases ht
  have hh := hasSum_single zero hzero
  change HasSum _ (K.lowForm 2 (preparedParentCellProbe D q)) at hh
  have hlocal :
      preparedParentSampledForestFibre D a j s 1 q (GN.trivial j) =
        ∑ γ : Fin 4 → Fin 4, localQuartic (j + 2) (s (Fin.last (j + 1))).1 1
          (preparedParentChargeProbe q γ) := rfl
  rw [hlocal]
  exact (printedPrepared_localQuartic_lowForm_eq D (by omega) (by omega)
    (receivingSamplingRadius_succ_le D (j + 1) (by omega)) _ q) ▸ hh

/-- The same packet density at the previous positive shell. The later
cutoff is supported on the earlier plateau by `cutoff_mul_next`. -/
@[expose] def Probe.atPreviousPositive {l n : ℕ} (q : Probe (l + 2) n) : Probe (l + 1) n where
  color := q.color
  packet i :=
    { density := (q.packet i).density
      smooth := (q.packet i).smooth
      supported := by
        intro p hp
        have hn := (q.packet i).supported hp
        change GMT17NativeShell.cutoff (l + 2) p ≠ 0 at hn
        change GMT17NativeShell.cutoff (l + 1) p ≠ 0
        intro he
        have h := GMT17NativeShell.cutoff_mul_next (l + 1) p
        rw [he, zero_mul] at h
        exact hn h.symm }

private theorem previousPositive_cellProbe_jetValue (D : InfraredShellData) {l n : ℕ}
    (q : Probe (l + 2) n) (i : Fin n) (α : JetLeg) (x : Position) :
    (preparedParentCellProbe D q.atPreviousPositive).jetValue i α x =
      (preparedParentCellProbe D q).jetValue i α x := by
  let b : Packet (l + 2) := if q.color i = α.1 then q.packet i else ⟨0, contDiff_const, by simp⟩
  let c : Packet (l + 1) := if q.atPreviousPositive.color i = α.1 then
    q.atPreviousPositive.packet i else ⟨0, contDiff_const, by simp⟩
  have hc : c.density = b.density := by
    change (if q.color i = α.1 then q.atPreviousPositive.packet i else _).density = _
    by_cases h : q.color i = α.1 <;> simp [h, b, Probe.atPreviousPositive]
  change (((preparedParentCellPacket D c α.1).jet α.2).value _) =
    (((preparedParentCellPacket D b α.1).jet α.2).value _)
  unfold preparedParentCellPacket
  rw [JetLowFunction.ofSmoothDensity_jet_value _ _ _ _ (preparedParentCellDensity_zero D (by omega) c),
    JetLowFunction.ofSmoothDensity_jet_value _ _ _ _ (preparedParentCellDensity_zero D (by omega) b)]
  have hfc : preparedParentCellDensity c = preparedParentCellDensity b := by
    funext p
    change (1 / 2 : ℂ) * c.density _ = (1 / 2 : ℂ) * b.density _
    rw [hc]
  rw [hfc]

/-- A matched prepared child also supplies precisely the all-slow
part of its outgoing unary fibre on the next shell's test packets. -/
theorem printedPreparedOutputTree_inheritedCarry_hasSum_of_childFibre (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1)) (R : KernelRoots chartCellFermi)
    (child : R.Ix → ShellTree j) (τ : ShellTree j) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let P (p : τ.Positions j) :=
      (τ.words a j (s ∘ Fin.castSucc) 0 p).flatMap (prepareWord (s (Fin.last (j + 1))).2)
    HasSum (fun i : {i : R.Ix // child i = τ} =>
      (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q.atPreviousPositive))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q.atPreviousPositive γ)
          (TreeWords.symbol (P p) d γ)) →
    let K := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let O := (R.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    HasSum (fun i : {i : R.Ix // child i = τ} =>
      (O.term (.inl (.inr i.val))).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ) (TreeWords.symbol (P p) d γ)) := by
  intro P h K O
  have he (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions j) :
      torusPairing (preparedParentChargeProbe q.atPreviousPositive γ) (TreeWords.symbol (P p) d γ) =
        torusPairing (preparedParentChargeProbe q γ) (TreeWords.symbol (P p) d γ) := rfl
  simp only [he] at h
  apply h.congr_fun
  intro i
  change (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q) =
    (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q.atPreviousPositive)
  simp only [JetKernel.lowForm, previousPositive_cellProbe_jetValue]

/-- At the first positive shell the compiled signed seed supplies all
inherited carry terms, without tying the fresh quartic to a readout. -/
theorem printedPreparedShellOneOutput_inheritedCarry_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (τ : ShellTree 0) (d : ℕ) (q : Probe 2 (2 * (d + 1))),
        let R := printedPreparedShellOneSeed D a z
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let O := (R.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
        let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        HasSum (fun i : {i : R.Ix // printedPreparedShellOneTree D a z i = τ} =>
          (O.term (.inl (.inr i.val))).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneSeed_hasSum_fibre D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz τ d q R K s O past
  have he : s ∘ Fin.castSucc = past := by
    funext i
    fin_cases i
    rfl
  have hl : (s (Fin.last 1)).2 = z := rfl
  have hcarry := printedPreparedOutputTree_inheritedCarry_hasSum_of_childFibre D a 0 s R
    (printedPreparedShellOneTree D a z) τ d q
    (by simpa only [he, hl] using H a z ha hz d q.atPreviousPositive τ)
  let F (i : {i : R.Ix // printedPreparedShellOneTree D a z i = τ}) :=
    (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  have hF := hcarry.congr_fun (g := F) (fun _ => rfl)
  change HasSum F _
  simpa only [he, hl] using hF

end TiltedIsing.Impl.Reference.GMT17Printed
