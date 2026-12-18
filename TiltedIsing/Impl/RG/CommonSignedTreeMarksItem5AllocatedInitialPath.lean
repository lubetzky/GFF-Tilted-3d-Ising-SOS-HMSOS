-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialEndpointInput
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointPathBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets

import Mathlib.Tactic

/-! # Paying an ordinary activity at an allocated initial child

The coefficient is read at the ordinary slot of a complete allocation
on the actual mixed finite prefix. It keeps its source-independent
activity and the selected internal links at shell zero.
-/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RemainderSlot

theorem endpointPositions_nil (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (⟨[], n, a, x⟩ : Item5RemainderSlot).endpointPositions = x := by
  funext i
  simpa only [endpointPositions, List.length_nil, Fin.castAdd_zero, Fin.cast_eq_self] using
    Fin.append_left x (fun j : Fin 0 => anchor (([] : SourceWord).get j)) i

end Item5RemainderSlot

/-- The regular component of the centered shell-zero Wick label uses
the same masked coefficient as the finite allocated input. -/
theorem Item5PrimitivePrefix.centeredChild_zero_regular_eq_jointFiniteAllocatedChild
    {D : KernelChart} (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    {r k n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (k + k + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    (z : Fin (k + k + n) → JetLeg × Pt) (i : Fin (r + 1)) :
    let H : Hist 0 := fun l => B.history l.val
    (item5CenteredChild a mask
      ((B.centeredPrefix F 0).component H (B.source 0) (subword e owner i) .regular) i z).2 =
      B.jointFiniteAllocatedChild F 0 a mask e owner z i := by
  classical
  intro H
  rw [B.jointFiniteAllocatedChild_eq_coefficient]
  simp only [item5CenteredChild, Item5CenteredState.component, ne_eq, not_true_eq_false,
    false_and, and_false, ite_false, item5AllocatedCoefficient, Item5Coefficient.read]
  rfl

/-- The complete ordinary input at the initial shell pays the selected
endpoint path from its joined norm, with the full degree factorial. -/
theorem Item5PrimitivePrefix.jointFiniteInput_zero_ordinary_path_le_of_joinedMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hz : (B.history 0).2 = 0) {κ κWide b τ q : ℝ}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide) (hq : 0 ≤ q)
    (hOrd : wickJoinedNormAt B.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal q)
    (n : ℕ) (hn : 2 ≤ n) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (P : Finset (Fin ((⟨[], n, a, x⟩ : Item5RemainderSlot).endpointLinks
      (infraredScale D.shell 0)).length)) :
    let u : Item5RemainderSlot := ⟨[], n, a, x⟩
    let s := infraredScale D.shell 0
    ‖B.jointFiniteInput F 0 [] n a x‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2 - 2) * s ^ jetWordOrder a *
      (Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) *
        Real.exp (τ * ∑ l ∈ P, conditionalRGScaledEdgeLength s
          ((u.endpointLinks s).get l).1 ((u.endpointLinks s).get l).2)) ≤ q := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = d + 2 := ⟨n - 2, by omega⟩
  subst n
  intro u s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hpath := u.endpointPathWeight_le_cover (by change 0 < d + 2 + 0; omega)
    hs hτ hκ P
  change Real.exp (κ * wickSpatialLength (wickSpatialSites s u.endpointPositions)) * _ ≤
    Real.exp (κWide * wickSpatialLength (wickSpatialSites s u.endpointPositions)) at hpath
  simp only [u, Item5RemainderSlot.endpointPositions_nil] at hpath
  rw [B.jointFiniteInput_zero_nil F hz]
  exact (mul_le_mul_of_nonneg_left hpath (by positivity)).trans
    (item5_ordinaryEndpointCoefficient_le_of_joinedMass _ hb hs hq hOrd d a x)

/-- An untouched child with empty allocated source word keeps its
required initial activity in the mixed prefix. The selected mask
may annihilate the coefficient, including at zero activity. -/
theorem Item5PrescribedExpansion.allocatedInitialOrdinary_path_le_of_tag
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (t : ℕ)
    (F : Item5JointWindow) {κ κWide b τ q : ℝ} {J : ℕ} {tags : Set (Option ℕ)}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide) (hq : 0 ≤ q)
    (hzX : (X.history 0).2 = 0) (hzY : (Y.history 0).2 = 0)
    (hX : X.OrdinaryEndpointBudget κWide b J tags q)
    (hY : Y.OrdinaryEndpointBudget κWide b J tags q) (hTag : none ∈ tags)
    {r k n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (k + k + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    (z : Fin (k + k + n) → JetLeg × Pt) (i : Fin (r + 1))
    (hWord : subword e owner i = []) (hDegree : 2 ≤ (a.words i).length) :
    let B := X.toPrimitive.replaceBefore Y.toPrimitive t
    let c := item5AllocatedCoefficient a e owner z i
    let u : Item5RemainderSlot := ⟨[], c.degree, c.label, c.sites⟩
    let s := infraredScale D.shell 0
    ∀ P : Finset (Fin (u.endpointLinks s).length),
      ‖B.jointFiniteAllocatedChild F 0 a mask e owner z i‖ *
        (b ^ c.degree / c.degree.factorial) * s ^ ((c.degree : ℝ) / 2 - 2) *
        s ^ jetWordOrder c.label *
        (Real.exp (κ * wickSpatialLength (wickSpatialSites s c.sites)) *
          Real.exp (τ * ∑ l ∈ P, conditionalRGScaledEdgeLength s
            ((u.endpointLinks s).get l).1 ((u.endpointLinks s).get l).2)) ≤ q := by
  intro B c u s P
  rw [Item5PrimitivePrefix.jointFiniteAllocatedChild_eq_coefficient]
  classical
  by_cases hm : mask i c.label
  · rw [ite_eq_left hm]
    change ‖c.read (B.jointFiniteInput F 0)‖ * _ * _ * _ * _ ≤ q
    have hB : B = (X.replaceBefore Y t).toPrimitive :=
      (Item5PrescribedExpansion.toPrimitive_replaceBefore X Y t).symm
    rw [hB]
    have hz : ((X.replaceBefore Y t).toPrimitive.history 0).2 = 0 := by
      change (if 0 < t then Y.history 0 else X.history 0).2 = 0
      split_ifs
      · exact hzY
      · exact hzX
    have hOrd := (Item5PrescribedExpansion.ordinaryEndpointBudget_replaceBefore hX hY t).1 hTag
    change c.word = [] at hWord
    unfold Item5Coefficient.read
    rw [hWord]
    exact Item5PrimitivePrefix.jointFiniteInput_zero_ordinary_path_le_of_joinedMass
      (X.replaceBefore Y t).toPrimitive F hz hb hτ hκ hq hOrd c.degree hDegree c.label c.sites P
  · rw [ite_eq_right hm, norm_zero]
    simpa only [zero_mul] using hq

end TiltedIsing.Impl.RG.Packet3
