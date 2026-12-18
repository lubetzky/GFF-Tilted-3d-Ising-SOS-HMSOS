-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryWickStep

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

/-! # Propagate the ordinary chronological mark at fixed weights -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem ordinaryBirth_memory_succ (j k : ℕ) (hk : k ≤ j) :
    memory (3 / 4) (j + 1) k = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * memory (3 / 4) j k := by
  have hsub : j + 1 - k = (j - k) + 1 := by omega
  unfold memory
  rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add (by norm_num), mul_comm]

/-- Propagate the actual ordinary marked remainder from a specified
positive or zero primitive birth. The tagged cap includes a distinct
untouched sibling and therefore needs its own induction constant. -/
theorem addressRemainderChange_ordinary_memory_of_birth
    {D : KernelChart} (P Q : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B C Ctag Ctrim aIn : ℝ}
    {a : ℕ → ℝ} {J : ℕ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (tags : Set (Option ℕ)) (hTags : P.OrdinaryEndpointBudget κWide bWide J tags q)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hq : 0 ≤ q)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hCtag : 0 ≤ Ctag) (hCtrim : 0 ≤ Ctrim)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (hTrim : ∀ (F : Item5JointWindow) (j : ℕ) (A : Item5OrdinaryRow → ENNReal),
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + 1)
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F j A) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass A κ b s t)
    (F : Item5Cutoff) (k : ℕ) (hkJ : k ≤ J) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive k
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (k + 1)
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ v ∈ ts, v ∈ tags
    let Mass (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ)
        (keep : List (Option ℕ) → Prop) :=
      let s := infraredScale D.shell n
      Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    let N n := Mass (old.addressRemainderChange new n) n
    let Cb := 8 * (c₁ / cΓ) * (B + D.item5OrdinaryBranchLocalConstant b M)
    let Cu := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
    let gap := (2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))
    Cb * δ ≤ 1 →
    Ctrim * (Cu + Cb * δ) ≤ gap →
    Ctrim * ((Cu + Cb * δ) * Ctag + Cb * C) ≤ gap * Ctag →
    (∀ n ≤ J, ∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new →
      Mass (Z.addressRemainder n) n all ≤ ENNReal.ofReal (B * δ) ∧
      Mass (Z.addressRemainder n) n tagged ≤ ENNReal.ofReal (B * q)) →
    N (k + 1) all ≤ ENNReal.ofReal (C * a k) →
    N (k + 1) tagged ≤ ENNReal.ofReal (Ctag * q * a k) →
    ∀ j, k ≤ j → j ≤ J →
      N (j + 1) all ≤ ENNReal.ofReal (C * a k * memory (3 / 4) j k) ∧
      N (j + 1) tagged ≤ ENNReal.ofReal (Ctag * q * a k * memory (3 / 4) j k) := by
  intro old new all tagged Mass N Cb Cu gap hCb hgap htag hside hseed hseedtag
  have hact := (hPQ.2.2.2 k hkJ).1
  have hCu : 0 ≤ Cu := by unfold Cu; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hCb₀ : 0 ≤ Cb := by unfold Cb; positivity [D.item5OrdinaryBranchLocalConstant_nonneg b M]
  have hSelf (j : ℕ) (hj : j = k) (hJ : j ≤ J) :
      N (j + 1) all ≤ ENNReal.ofReal (C * a k * memory (3 / 4) j k) ∧
      N (j + 1) tagged ≤ ENNReal.ofReal (Ctag * q * a k * memory (3 / 4) j k) := by
    subst j
    simpa [memory] using And.intro hseed hseedtag
  intro j
  induction j with
  | zero => intro hk hJ; exact hSelf 0 (Nat.eq_zero_of_le_zero hk).symm hJ
  | succ j ih =>
    intro hk hJ
    by_cases hEq : j + 1 = k
    · exact hSelf (j + 1) hEq hJ
    have hkj : k ≤ j := by omega
    obtain ⟨hIH, hIHtag⟩ := ih hkj (Nat.le_of_succ_le hJ)
    let mem := memory (3 / 4) j k
    let U := C * a k * mem
    let V := Ctag * q * a k * mem
    have hm : 0 ≤ mem := by unfold mem memory; positivity
    have hU : 0 ≤ U := by unfold U; positivity
    have hV : 0 ≤ V := by unfold V; positivity
    have hbirth (u : ℕ) (hu : some k = some u) : u < j + 1 := by
      rw [← Option.some.inj hu]
      exact Nat.lt_succ_of_le hkj
    obtain ⟨hu, hb', hut, hbt⟩ :=
      P.ordinaryWickMarkMass_inherited_le_of_admissible Q hP hQ tags hTags hκ hτ hrate hb
        h₁ hΓ hδ hδ₁ hq hB hU hV hsmall hzδ hdegree F (j + 1) (Nat.succ_pos j) hJ
        (some k) hbirth hCb
        ⟨(hside _ hJ old (Or.inl rfl)).1, (hside _ hJ new (Or.inr rfl)).1⟩
        ⟨(hside _ hJ old (Or.inl rfl)).2, (hside _ hJ new (Or.inr rfl)).2⟩ hIH hIHtag
    have hOld : old.history (j + 1) = P.history (j + 1) :=
      ite_eq_right (Nat.not_lt.mpr (Nat.le_succ_of_le hkj))
    have hNew : new.history (j + 1) = P.history (j + 1) :=
      ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_succ hkj))
    have hz : ‖(new.history (j + 1)).2‖ ≤ 1 / 96 := by
      rw [hNew]
      exact (hP.2.2.2.2.2.2 (j + 1) hJ).2.1.trans hsmall
    have applyStep (keep : List (Option ℕ) → Prop) {E : ℝ} (hE : 0 ≤ E)
        (hprev : N (j + 1) keep ≤ ENNReal.ofReal E)
        (hwick : ENNReal.ofReal Ctrim *
          (old.ordinaryWickMarkMass new F (j + 1) true κ b τ keep +
            old.ordinaryWickMarkMass new F (j + 1) false κ b τ keep) ≤
          ENNReal.ofReal (gap * E)) :
        N (j + 2) keep ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * E) :=
      old.addressRemainderChange_ordinary_induction_of_wickMass new j F τ keep (hValid (j + 1))
        κ b Ctrim E hκ (zero_le_one.trans hb) hE hz (hOld.trans hNew.symm)
        (hTrim F.1 (j + 1)) hprev hwick
    have hwick :
        ENNReal.ofReal Ctrim * (old.ordinaryWickMarkMass new F (j + 1) true κ b τ all +
          old.ordinaryWickMarkMass new F (j + 1) false κ b τ all) ≤ ENNReal.ofReal (gap * U) := by
      refine (mul_le_mul' le_rfl (add_le_add hu hb')).trans ?_
      change ENNReal.ofReal Ctrim * (ENNReal.ofReal (Cu * U) + ENNReal.ofReal (Cb * δ * U)) ≤ _
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ Cu * U) (by positivity : 0 ≤ Cb * δ * U),
        ← ENNReal.ofReal_mul hCtrim]
      exact ENNReal.ofReal_le_ofReal
        (by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hgap hU)
    have hwickTag :
        ENNReal.ofReal Ctrim * (old.ordinaryWickMarkMass new F (j + 1) true κ b τ tagged +
          old.ordinaryWickMarkMass new F (j + 1) false κ b τ tagged) ≤ ENNReal.ofReal (gap * V) := by
      refine (mul_le_mul' le_rfl (add_le_add hut hbt)).trans ?_
      change ENNReal.ofReal Ctrim *
        (ENNReal.ofReal (Cu * V) + ENNReal.ofReal (Cb * δ * V + Cb * q * U)) ≤ _
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ Cu * V)
        (by positivity : 0 ≤ Cb * δ * V + Cb * q * U), ← ENNReal.ofReal_mul hCtrim]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (Ctrim * ((Cu + Cb * δ) * Ctag + Cb * C)) * (q * a k * mem) := by unfold U V; ring
        _ ≤ (gap * Ctag) * (q * a k * mem) := mul_le_mul_of_nonneg_right htag (by positivity)
        _ = gap * V := by unfold V; ring
    rw [ordinaryBirth_memory_succ j k hkj]
    refine ⟨(applyStep all hU hIH hwick).trans_eq ?_, (applyStep tagged hV hIHtag hwickTag).trans_eq ?_⟩
    · exact congrArg ENNReal.ofReal (by unfold U mem; ring)
    · exact congrArg ENNReal.ofReal (by unfold V mem; ring)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
