-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedDatumTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedFreshTransport
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import Mathlib.Tactic

/-! # The common color datum at a positive Taylor shell -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The retained external factor of the cell-to-physical transformation. -/
@[expose] noncomputable def foldedTaylorSymbolFactor (D : AdaptedInfraredCutoffData)
    {n : ℕ} (α : Fin n → Fin 4) (u : Fin n → Momentum) : ℂ :=
  let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
  (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (α i) (u i)

/-- The symbol relation propagated on each incoming child at the
current receiver. The phase and Jacobian multiply the ordered word
before the contraction is applied. -/
@[expose] def FoldedTaylorChildTransport (D : AdaptedInfraredCutoffData) (E : InfraredShellData)
    (j : ℕ) (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p) : Prop :=
  ∀ n (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → Momentum),
    JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α q →
    (∑ i, infraredPhysicalMomenta chartCellFermi α q i) = 0 →
    (∑ i, referenceFlavorCharge (α i)) = 0 →
    K.symbol n α q = foldedTaylorSymbolFactor D α q *
      U.symbol n α (foldedCellToPhysicalMomentum D ∘ q)

/-- The fresh address of the folded Taylor schedule and the physical
local quartic satisfy the incoming symbol relation on the whole plateau. -/
theorem foldedTaylorFresh_childTransport (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (c : ℂ) :
    FoldedTaylorChildTransport D E j (preparedParentPrintedQuarticKernel E j (4 * c))
      (jetLocalQuartic D.shell.p ((|D.A.toLinearEquiv.toLinearMap.det| : ℝ) * c)) :=
  fun n α q hq _ hα => foldedTaylorFresh_symbol_transport D E hj c n α q hq hα

/-- The same outgoing divisor normalizes both transported child
symbols, even at a degree where the symbol is zero. -/
theorem FoldedTaylorChildTransport.normalize {D : AdaptedInfraredCutoffData} {E : InfraredShellData}
    {j : ℕ} {K : JetKernel chartCellFermi} {U : JetKernel D.shell.p}
    (h : FoldedTaylorChildTransport D E j K U) (ζ : ℂ) :
    FoldedTaylorChildTransport D E j (K.normalize ζ) (U.normalize ζ) := by
  intro n α q hq hzero hα
  rw [JetKernel.symbol_normalize, JetKernel.symbol_normalize, h n α q hq hzero hα]
  ring

/-- The signed color contractions on the two charts use the same
child order, retained selection and internal words. No summation over
kernel trees has occurred in this comparison. -/
theorem foldedTaylorColorContraction_transport_of_childSymbols
    (D : AdaptedInfraredCutoffData) (cut : {x : ℝ // 0 < x})
    (hcut : cut.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (E : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → JetKernel chartCellFermi)
    {κ b s c₁ cΓ κ' b' s' c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w₀ z j 1) κ s c₁ cΓ)
    (hκ : 0 < κ) (hb : 0 < b) (hK : ∀ v, (K v).FiniteAt κ b s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j))
    (hKN : ∀ v, (K v).ReferenceFlavorNeutral)
    (hκ' : 0 < κ') (hb' : 0 < b') :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) cut hcut
    let g := printedFixedRatioFoldedLine E w₀ z j 1
    let g' := sourceRGShellPairing D' (criticalComplexShells D' (fun k => (z k : ℂ)) true j)
    ∀ P : Fin r → JetKernel D'.shell.p,
      JetKernelTreeShellControl g' κ' s' c₁' cΓ' →
      (∀ v, (P v).FiniteAt κ' b' s') →
      (∀ v, (P v).ExactMomentumSupport (jetEnlargedSamplingRadius D' j)) →
      (∀ v, (P v).ReferenceFlavorNeutral) →
      (∀ v, FoldedTaylorChildTransport D' E j (K v) (P v)) →
      FoldedTaylorChildTransport D' E j (JetKernel.oneStepColorContraction g r d K)
        (JetKernel.oneStepColorContraction g' r d P) := by
  classical
  intro D' g g' P S' hP hExact' hPN hChild n α q hq hzero hα
  let _ : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let mask (v : Fin r) (a : Fin (d.degree v + 2) → Fin 4) : Prop :=
    ∀ i, (a i).val % 2 = 0 ↔ d.color v i = true
  have hmask :
      (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
        mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
    funext v c
    apply propext
    exact (finCongr (d.length v).symm).forall_congr_left
  let T := foldedCellToPhysicalMomentum D'
  have hmasked {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
      (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2) :
      let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
        mask v (fun i => (c (Fin.cast (ht v).symm i)).1)
      let hEven v := (ht v).symm ▸ d.even v
      (JetKernel.oneStepMaskedContraction g A he hEven M K).symbol n α q =
        foldedTaylorSymbolFactor D' α q *
          (JetKernel.oneStepMaskedContraction g' A he hEven M P).symbol n α (T ∘ q) := by
    by_cases hen : e = n + 1
    · subst e
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact foldedTaylorMaskedContraction_transport_of_childSymbols D cut hcut E w₀ z hz hj hguard
        A (fun v => (ht v).symm ▸ d.even v) d.degree ht K mask S hκ hb hK hExact hKN hκ' hb'
        α q hq P S' hP hExact' hPN (foldedTaylorPhysicalCarrier_of_exact D' E hj α q hq.1 hzero hα)
        (fun v => hChild v)
    · simp only [JetKernel.symbol, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector,
        dite_eq_right (Ne.symm hen), zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  unfold JetKernel.oneStepColorContraction
  rw [← hmask]
  exact hmasked d.family d.nonconstant d.length

end TiltedIsing.Impl.Reference.GMT17Printed
