-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTailScalarExit
import Mathlib.Tactic

/-! # The recurrence from two caps -/

public section
open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG.Weak51

/-- The weighted rooted vacuum mass of one chronological switch,
with the ordered source tests at the restored output. -/
@[expose] noncomputable def packet9RouteBWeightedRootedVacuumMass {G : KernelChart} {m : ℕ} (P Y : Item5PrescribedExpansion G)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (κ τ : ℝ) (j : ℕ)
    (F : Item5Cutoff) (t : Option (Fin (j + 1))) : ENNReal :=
  let row : Option (Fin (j + 1)) → (e : PosWord) → Item5VacuumRootAddress (e.1 :: e.2) → ENNReal
    | none => Item5Observation.weightedVacuumRow P.toPrimitive
        (P.toPrimitive.replaceBefore Y.toPrimitive 0) j F κ τ false ∅
    | some a => Item5Observation.weightedVacuumRow
        (P.toPrimitive.replaceBefore Y.toPrimitive a.val)
        (P.toPrimitive.replaceBefore Y.toPrimitive (a.val + 1)) j F κ τ false ∅
  ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' u : Pt,
    ∑' v : Item5VacuumRootedLabel d m,
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      (∏ i, ‖A i (out.1.val i)‖ₑ) *
        row t (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩

private theorem ofReal_add_halves (x : ℝ) : ENNReal.ofReal (x / 2) + ENNReal.ofReal (x / 2) =
    ENNReal.ofReal x := by
  by_cases h : 0 ≤ x
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : x / 2 ≤ 0),
      ENNReal.ofReal_of_nonpos (le_of_not_ge h), zero_add]

/-- The marked and unmarked caps propagate together at every depth.
The two scalar exit estimates then give the original recurrence. -/
theorem packet9RouteBSubwordRecurrence_of_twoCapChannels {G : KernelChart} {m : ℕ}
    (Y P : Item5PrescribedExpansion G) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (J : ℕ) (b θ α lam C : ℝ) (κ τ cap side : ℕ → ℝ)
    (ha : 0 ≤ α) (had : α ≤ decay (1/4)) (hs : ∀ q, 0 ≤ side q ∧ side q ≤ cap q)
    (hk : 0 ≤ κ m) (ht : 0 ≤ τ m) :
    let I := Σ q : ℕ, Fin (q+1) ↪o Fin (m+1)
    let M (l : ℕ) F (i : I) t :=
      packet9RouteBTailIncomingMass Y P (A ∘ i.2) F (κ i.1) b (τ i.1) (J+l) t
    let w (i : I) t := packet9RouteBSubwordWeight G.shell θ J i.1 t
    let d := decay (1/4)
    let B (l : ℕ) (i : I) (t : Option ℕ) :=
      w i t * (if t.isNone then cap i.1 else side i.1) * d^l
    let ok l F := ∀ i t, M l F i t ≤ ENNReal.ofReal (B l i t)
    let fee l i t := ENNReal.ofReal ((d - α) * B l i t / 2)
    let V l F := packet9RouteBWeightedRootedVacuumMass P Y A (κ m) (τ m) (J+l) F
    let last (l : ℕ) := some (Fin.last (J+l))
    let z := ((m+1).factorial : ℂ) * (((lam ^ (m+1))⁻¹ : ℝ) : ℂ)
    let E (l : ℕ) := ENNReal.ofReal (C * (2:ℝ)^(-(1/128:ℝ)*J) * d^l / 2)
    ∀ old fresh : ℕ → Item5Cutoff → I → Option ℕ → ENNReal,
    (∀ F, ok 0 F) →
    (∀ l F i t, M (l+1) F i t ≤ ENNReal.ofReal α * M l F i t +
      (old l F i t + fresh l F i t)) →
    (∀ l F, ok l F → ∀ i p, old l F i (some p) ≤ fee l i (some p)) →
    (∀ l F, ok l F → ∀ i, old l F i none ≤ fee l i none) →
    (∀ l F, ok l F → ∀ i t, fresh l F i t ≤ fee l i t) →
    (∀ l F, ok l F → ‖z‖ₑ * ∑ t ∈ Finset.univ.erase (last l), V l F t ≤ E l) →
    (∀ l F, ok l F → ‖z‖ₑ * V l F (last l) ≤ E l) →
    Packet9RouteBSubwordRecurrence Y P A J b θ α lam C κ τ cap := by
  intro I M w d B ok fee V last z E old fresh hseed hsplit hU hI hFresh hPast hNow
  have hd : 0 ≤ d := ha.trans had
  have hw (i : I) t : 0 ≤ w i t := by
    have hp : 0 < infraredScale G.shell J := div_pos G.shell.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    split <;> positivity
  have hb l i t : 0 ≤ B l i t ∧ B l i t ≤ w i t * cap i.1 * d^l := by
    obtain ⟨h₀,h₁⟩ := hs i.1
    have h₂ := h₀.trans h₁
    have h₃ := hw i t
    unfold B
    split <;> constructor <;> first | positivity | exact le_rfl | gcongr
  have step l F (h : ok l F) i t :
      M (l+1) F i t ≤ ENNReal.ofReal α * M l F i t + ENNReal.ofReal ((d-α)*B l i t) := by
    have ho : old l F i t ≤ fee l i t := by
      cases t with
      | none => exact hI l F h i
      | some p => exact hU l F h i p
    exact (hsplit l F i t).trans (add_le_add le_rfl
      ((add_le_add ho (hFresh l F h i t)).trans_eq (ofReal_add_halves _)))
  have allOk (F : Item5Cutoff) (l : ℕ) : ok l F := by
    induction l with
    | zero => exact hseed F
    | succ l ih =>
      intro i t
      have h := (hb l i t).1
      refine (step l F ih i t).trans ((add_le_add (mul_le_mul_right (ih i t)
        (ENNReal.ofReal α)) le_rfl).trans_eq ?_)
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg ha h)
        (mul_nonneg (sub_nonneg.mpr had) h)]
      apply congrArg ENNReal.ofReal
      unfold B
      rw [pow_succ]
      ring
  constructor
  · intro q slots F t
    refine (hseed F ⟨q,slots⟩ t).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [pow_zero, mul_one] using (hb 0 ⟨q,slots⟩ t).2
  · intro l q slots F t _ _
    exact (step l F (allOk F l) ⟨q,slots⟩ t).trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb l ⟨q,slots⟩ t).2
        (sub_nonneg.mpr had))))
  · intro l F _
    refine (packet9_tailExitMass_le_weightedRooted P Y (J+l) F A lam hk ht).trans ?_
    change ‖z‖ₑ * ∑ t, V l F t ≤ _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (last l)), mul_add]
    exact (add_le_add (hPast l F (allOk F l)) (hNow l F (allOk F l))).trans_eq (ofReal_add_halves _)

end TiltedIsing.Impl.RG.Weak51
end
