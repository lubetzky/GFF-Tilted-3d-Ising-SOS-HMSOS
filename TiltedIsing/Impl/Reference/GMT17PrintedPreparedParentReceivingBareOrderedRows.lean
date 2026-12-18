-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePacket
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePacket
import Mathlib.Tactic

/-! # Ordered determinant and packet rows in the unary bare seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The bare kernel, fast determinant and ordered probe in one complete
tuple. The black, white and retained blocks have their actual lengths. -/
@[expose] noncomputable def printedPreparedBareOrderedRow {R : ℝ} {m N : ℕ}
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (φ : JetLowFamily R N)
    (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) : ℂ :=
  (printedPreparedBareTerm a e).value (m + m + N) (fun j => (v j).1) (fun j => (v j).2) *
    (jetKernelOneStepCovariance
      ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
      (fun j => v (Fin.castAdd N j))).det *
    ∏ j : Fin N, φ.jetValue (π j) (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2

/-- The canonical mask reads the ordered tuple at each original input
occurrence. A rejected tuple contributes zero. -/
@[expose] noncomputable def printedPreparedBareMaskedRow {m N : ℕ}
    (d : JetKernelOneStepColorDatum 1) (hc : d.pairs + d.pairs + d.external = m + m + N)
    (F : (Fin (m + m + N) → JetLeg × Position) → ℂ)
    (v : Fin (m + m + N) → JetLeg × Position) : ℂ :=
  if d.mask 0 (fun j => (v (Fin.cast hc ((d.family.words 0).get j))).1) then F v else 0

private theorem bareOrderedRow_reindex {R : ℝ} {m₁ m₂ N₁ N₂ : ℕ}
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint)
    (hm : m₁ = m₂) (hn : N₁ = N₂) (φ : JetLowFamily R N₂)
    (π : Equiv.Perm (Fin N₂)) (v : Fin (m₂ + m₂ + N₂) → JetLeg × Position) :
    let hc : m₁ + m₁ + N₁ = m₂ + m₂ + N₂ := by rw [hm, hn]
    let E := finCongr hn
    printedPreparedBareOrderedRow (m := m₁) D a e (fun j => φ (E j))
      (E.trans (π.trans E.symm)) (fun j => v (Fin.cast hc j)) =
      printedPreparedBareOrderedRow (m := m₂) D a e φ π v := by
  subst m₂ N₂
  simp [printedPreparedBareOrderedRow, finCongr]

private theorem bareMaskedRow_reindex {R : ℝ} {m N : ℕ}
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (d : JetKernelOneStepColorDatum 1)
    (hm : d.pairs = m) (hn : d.external = N) (φ : JetLowFamily R N)
    (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :
    let hc : d.pairs + d.pairs + d.external = m + m + N := by rw [hm, hn]
    let E := finCongr hn
    let L := Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl (JetLeg × Position))
    printedPreparedBareMaskedRow d rfl
      (printedPreparedBareOrderedRow D a e (fun j => φ (E j)) (E.trans (π.trans E.symm))) (L v) =
      printedPreparedBareMaskedRow d hc (printedPreparedBareOrderedRow D a e φ π) v := by
  intro hc E L
  have hL : L v = fun j => v (Fin.cast hc j) := by
    funext j
    simp [L, Equiv.arrowCongr_apply]
  unfold printedPreparedBareMaskedRow
  rw [hL]
  change (if d.mask 0 (fun j => (v (Fin.cast hc ((d.family.words 0).get j))).1) then
    printedPreparedBareOrderedRow D a e (fun j => φ (E j)) (E.trans (π.trans E.symm))
      (fun j => v (Fin.cast hc j)) else 0) = _
  rw [bareOrderedRow_reindex D a e hm hn φ π v]

private theorem unaryBare_orderedRow_summable
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (i : JetKernelOneStepCanonicalSelfIndex)
    (n : ℕ) (hn : i.datum.external = n + 2) (q : Probe 1 (n + 2))
    (T : ℝ) (hT : 0 < T)
    (hcov : ∀ l r, ‖((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value l r‖ ≤ T ^ 2)
    (hpin : let d := i.datum
      let pin : Fin d.external := ⟨0, by
        have h := d.nonconstant
        change 2 ≤ d.external at h
        omega⟩
      Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
        (v (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family
          ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => printedPreparedBareTerm a e))
          T (fun _ _ => 1) v.val))
    (π : Equiv.Perm (Fin i.datum.external)) :
    let d := i.datum
    let φ := preparedParentCellProbe D q
    let ψ : JetLowFamily (chartCellSamplingRadius D 1) d.external := fun j => φ (Fin.cast hn j)
    Summable (printedPreparedBareMaskedRow d rfl (printedPreparedBareOrderedRow D a e ψ π)) := by
  intro d φ ψ
  let m := d.pairs
  let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let K := printedPreparedBareTerm a e
  let E (j : Fin 1) : Even (d.family.words j).length := (d.length j).symm ▸ d.even j
  let P (v : Fin (m + m + d.external) → JetLeg × Position) :=
    ∏ j : Fin d.external, ψ.jetValue (π j)
      (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2
  let F (σ : Equiv.Perm (Fin m)) (v : Fin (m + m + d.external) → JetLeg × Position) :=
    jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) σ v
  have hφ := preparedParentCellProbe_summableFirst D le_rfl q
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hn.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  have hpEq : Fin.cast hn.symm 0 = (⟨0, by
      have h := d.nonconstant
      change 2 ≤ d.external at h
      omega⟩ : Fin d.external) := Fin.ext rfl
  have hpin' : Summable (fun v : {v : Fin (m + m + d.external) → JetLeg × Position //
      (v (Fin.natAdd (m + m) (Fin.cast hn.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
    rw [hpEq]
    exact hpin
  have hS (σ : Equiv.Perm (Fin m)) : Summable (fun v => F σ v * P v) :=
    unary_packet_summable (m := m) hn d.family E g d.mask K T hT hcov ψ hψ hpin' π σ
  have hSum : Summable (fun v => ∑ σ : Equiv.Perm (Fin m),
      d.family.wickSign * (F σ v * P v)) :=
    summable_sum fun σ _ => (hS σ).mul_left _
  refine (hSum.mul_left (pairNormalization m)).congr fun v => ?_
  calc
    _ = pairNormalization m * ((∑ σ : Equiv.Perm (Fin m), d.family.wickSign * F σ v) * P v) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [show (∑ σ : Equiv.Perm (Fin m), d.family.wickSign * F σ v) = _ from
        unary_masked_wick_sum (m := m) (n := d.external) d.family K d.mask g.value v]
      let Q := d.mask 0 (fun j => (v ((d.family.words 0).get j)).1)
      let A := K.value (m + m + d.external) (fun j => (v j).1) (fun j => (v j).2) *
        (jetKernelOneStepCovariance g.value (fun j => v (Fin.castAdd d.external j))).det
      change pairNormalization m * ((pairNormalization m * (if Q then A else 0)) * P v) =
        if Q then A * P v else 0
      by_cases hQ : Q
      · rw [ite_eq_left hQ, ite_eq_left hQ, ← mul_assoc, ← mul_assoc,
          pairNormalization_mul_self, one_mul]
      · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero, zero_mul, mul_zero]

/-- The products of the determinant and the (permuted) probe are
summable for each original mask, on the same bare interval for every
valence. The majorant is the pinned product-top Wick estimate. -/
theorem printedPreparedBare_maskedRow_summable (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (e : BareEndpoint)
      (i : JetKernelOneStepCanonicalSelfIndex) (m n : ℕ)
      (hm : i.datum.pairs = m) (hn : i.datum.external = n + 2)
      (q : Probe 1 (n + 2)) (π : Equiv.Perm (Fin (n + 2))),
      let φ := preparedParentCellProbe D q
      let hc : i.datum.pairs + i.datum.pairs + i.datum.external = m + m + (n + 2) := by
        rw [hm, hn]
      Summable (printedPreparedBareMaskedRow i.datum hc (printedPreparedBareOrderedRow D a e φ π)) := by
  obtain ⟨r, T, hr, hT, hcov, hpin⟩ := printedPreparedTopBare_pinnedMajorant D
  refine ⟨r, hr, ?_⟩
  intro a ha e i m n hm hn q π φ hc
  let d := i.datum
  let ψ : JetLowFamily (chartCellSamplingRadius D 1) d.external := fun j => φ (Fin.cast hn j)
  let E := finCongr hn
  let σ : Equiv.Perm (Fin d.external) := E.trans (π.trans E.symm)
  have hS := unaryBare_orderedRow_summable D a e i n hn q T hT hcov (hpin a ha e i) σ
  change Summable (printedPreparedBareMaskedRow d rfl (printedPreparedBareOrderedRow D a e ψ σ)) at hS
  let L := Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl (JetLeg × Position))
  refine (L.summable_iff.mpr hS).congr fun v => ?_
  exact bareMaskedRow_reindex D a e d hm hn φ π v

/-- Every actual canonical raw test is a sum of the masked determinant
rows on the common black, white and retained tuple. The input and
packet factorials are retained explicitly. -/
theorem printedPreparedBare_lowForm_eq_maskedRows (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (e : BareEndpoint)
      (i : JetKernelOneStepCanonicalSelfIndex) (m n : ℕ)
      (hm : i.datum.pairs = m) (hn : i.datum.external = n + 2)
      (q : Probe 1 (n + 2)),
      let φ := preparedParentCellProbe D q
      let hc : i.datum.pairs + i.datum.pairs + i.datum.external = m + m + (n + 2) := by
        rw [hm, hn]
      ((printedPreparedTopOutput D a).term (.inr (.inl (i, e)))).lowForm n φ =
        (printedPreparedFibreFactor (n + 2) * printedPreparedFibreFactor (m + m + (n + 2)) *
          pairNormalization m) *
          ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
            ∑' v, printedPreparedBareMaskedRow i.datum hc
              (printedPreparedBareOrderedRow D a e φ π) v := by
  obtain ⟨r, hr, H⟩ := printedPreparedTopUnary_lowForm D
  refine ⟨r, hr, ?_⟩
  intro a ha e i m n hm hn q φ hc
  let d := i.datum
  let ψ : JetLowFamily (chartCellSamplingRadius D 1) d.external := fun j => φ (finCongr hn j)
  have Hraw := H a ha e i n hn q
  change _ = (printedPreparedFibreFactor (n + 2) *
      printedPreparedFibreFactor (d.pairs + d.pairs + d.external) * pairNormalization d.pairs) *
      ∑ π : Equiv.Perm (Fin d.external), (Equiv.Perm.sign π : ℂ) *
        ∑' v, printedPreparedBareMaskedRow d rfl (printedPreparedBareOrderedRow D a e ψ π) v at Hraw
  rw [Hraw]
  have hFactor : (printedPreparedFibreFactor (n + 2) *
      printedPreparedFibreFactor (d.pairs + d.pairs + d.external) * pairNormalization d.pairs) =
      printedPreparedFibreFactor (n + 2) * printedPreparedFibreFactor (m + m + (n + 2)) *
        pairNormalization m := by rw [hc, hm]
  rw [hFactor]
  apply congrArg (fun x : ℂ => (printedPreparedFibreFactor (n + 2) *
    printedPreparedFibreFactor (m + m + (n + 2)) * pairNormalization m) * x)
  let E := finCongr hn
  refine Fintype.sum_equiv E.permCongr _ _ fun σ => ?_
  change (Equiv.Perm.sign σ : ℂ) * (∑' v, printedPreparedBareMaskedRow d rfl
    (printedPreparedBareOrderedRow D a e ψ σ) v) =
      (Equiv.Perm.sign (E.permCongr σ) : ℂ) * (∑' v, printedPreparedBareMaskedRow d hc
        (printedPreparedBareOrderedRow D a e φ (E.permCongr σ)) v)
  simp only [Equiv.Perm.sign_permCongr]
  apply congrArg ((Equiv.Perm.sign σ : ℂ) * ·)
  let L := Equiv.arrowCongr (finCongr hc.symm) (Equiv.refl (JetLeg × Position))
  rw [← L.tsum_eq]
  apply tsum_congr
  intro v
  have hσ : E.trans ((E.permCongr σ).trans E.symm) = σ := by ext j; simp [Equiv.permCongr]
  have he := bareMaskedRow_reindex D a e d hm hn φ (E.permCongr σ) v
  change printedPreparedBareMaskedRow d rfl
    (printedPreparedBareOrderedRow D a e ψ (E.trans ((E.permCongr σ).trans E.symm))) (L v) = _ at he
  rw [hσ] at he
  exact he

end TiltedIsing.Impl.Reference.GMT17Printed
