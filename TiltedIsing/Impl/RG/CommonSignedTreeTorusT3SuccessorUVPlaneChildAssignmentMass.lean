-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildWindowMass
import Mathlib.Tactic

/-! # Summing all original assigned child queries at one pivot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- For the emitted word of one bare history, the queries of every exterior
coordinate cost at most the degree factorial and two Fermi labels per
slot. In the assignment sum, a nonzero row fixes the colour, so that
its original labels are recovered from its ordered spatial word. -/
theorem uvPlaneChild_queryMass_le_of_assignedMass
    [LinearOrder FieldOccurrence] {n m d : ℕ} (pivot : Fin n)
    (sites : ℕ ≃ HexCoord) (pin : Pt) (p : Fin 2 → ℝ × ℝ)
    (colour : Fin m → Fin 4)
    (A : (Fin m → Fin (2*d)) → Finset (Fin (2*d)) → ℂ)
    (B : (Fin m → Pt) → ℝ≥0∞) (W : (Fin m → Pt) → ℝ≥0∞)
    (queryWeight : (Fin n → Pt) → ℝ≥0∞) :
    let out := firstTreeWindowOutput sites d
    let signedOut := firstTreeWindowOutput (uvPlaneSupportSites sites) d
    let y (f : Fin m → Fin (2*d)) := fun i => torusFirstStepModeCoordinates (out (f i)).2
    (∀ f U, A f U ≠ 0 →
      (U = Finset.univ.image f ∧ U.card = m) ∧ ∀ i, (out (f i)).1 = colour i) →
    (∀ f U α x, A f U ≠ 0 → Finset.univ.image
      (initialEndpoint_originalTuple α (fun i => -x i)) = U.image signedOut →
      queryWeight x = W (y f)) →
    (∀ f, W (y f) * ‖A f (Finset.univ.image f)‖ₑ ≤ B (y f)) →
    let row (f : Fin m → Fin (2*d)) (U : Finset (Fin (2*d)))
        (α : Fin n → Fin 4) (x : Fin n → Pt) :=
      let v := initialEndpoint_originalTuple α (fun i => -x i)
      if x pivot = pin ∧ Finset.univ.image v = U.image signedOut then
        (initialEndpoint_orderingSign v * infraredFermiPhase p α x) *
          (A f U * initialEndpoint_orderingSign
            (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
      else 0
    (∑ f, ∑ U, ∑' α, ∑' x, queryWeight x * ‖row f U α x‖ₑ) ≤
      (2 : ℝ≥0∞)^n * (n.factorial : ℝ≥0∞) *
        ∑ root : Fin m, ∑' x : {x : Fin m → Pt // x root = pin}, B x.val := by
  intro out signedOut y hout hweight hB row
  let C := (2 : ℝ≥0∞)^n * (n.factorial : ℝ≥0∞)
  let good (f : Fin m → Fin (2*d)) : Prop := ∀ i, (out (f i)).1 = colour i
  let major (f : Fin m → Fin (2*d)) (U : Finset (Fin (2*d))) :=
    if good f ∧ U = Finset.univ.image f then
      ∑ root : Fin m, if y f root = pin then B (y f) else 0
    else 0
  have hrow (f) (U) : (∑' α, ∑' x, queryWeight x * ‖row f U α x‖ₑ) ≤ C * major f U := by
    by_cases h : A f U = 0
    · have hz (α) (x) : row f U α x = 0 := by
        simp only [row, h, zero_mul, mul_zero, ite_self]
      simp only [hz, enorm_zero, mul_zero, tsum_zero, zero_le]
    obtain ⟨⟨hU, _⟩, hc⟩ := hout f U h
    have he (α) (x) : queryWeight x * ‖row f U α x‖ₑ =
        W (y f) * ‖row f U α x‖ₑ := by
      by_cases hq : x pivot = pin ∧ Finset.univ.image
          (initialEndpoint_originalTuple α (fun i => -x i)) = U.image signedOut
      · rw [hweight f U α x h hq.2]
      · simp only [row, ite_eq_right hq, enorm_zero, mul_zero]
    simp_rw [he]
    have hs := uvPlaneOuterWindowRow_pinnedQueryMass_le pivot sites U pin p (A f U)
      (fun _ => W (y f))
    refine hs.trans (mul_le_mul' le_rfl ?_)
    simp only [major, ite_eq_left (show good f ∧ U = Finset.univ.image f from ⟨hc,hU⟩)]
    split
    · rename_i hpin
      obtain ⟨a, ha⟩ := hpin.2
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ha
      rw [hU] at hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      have hi : y f i = pin := by
        change firstTreeWindowOutput (uvPlaneSupportSites sites) d (f i) = (a,-pin) at he
        rw [uvPlaneSupportSites_windowOutput] at he
        exact neg_inj.mp (congrArg Prod.snd he)
      rw [hU]
      exact (hB f).trans (by
        have hb := Finset.single_le_sum (s := Finset.univ)
          (f := fun root => if y f root = pin then B (y f) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ i)
        rwa [ite_eq_left hi] at hb)
    · exact bot_le
  have hassign (root : Fin m) :
      (∑ f, if good f then (if y f root = pin then B (y f) else 0) else 0) ≤
        ∑' x : {x : Fin m → Pt // x root = pin}, B x.val := by
    let E := {f : Fin m → Fin (2*d) // good f ∧ y f root = pin}
    let mapOut (f : E) : {x : Fin m → Pt // x root = pin} := ⟨y f.val, f.property.2⟩
    have hinj : Function.Injective mapOut := by
      intro f g h
      apply Subtype.ext
      funext i
      apply firstTreeWindowOutput_injective sites d
      exact Prod.ext ((f.property.1 i).trans (g.property.1 i).symm)
        (torusFirstStepModeCoordinates.injective (congrFun (congrArg Subtype.val h) i))
    have hf (f : Fin m → Fin (2*d)) :
        (if good f then (if y f root = pin then B (y f) else 0) else 0) =
          if good f ∧ y f root = pin then B (y f) else 0 := by
      by_cases hg : good f <;> by_cases hp : y f root = pin <;> simp [hg, hp]
    simp_rw [hf, ← tsum_fintype (L := SummationFilter.unconditional _)]
    have he : (∑' f : E, B (y f.val)) =
        ∑' f, if good f ∧ y f root = pin then B (y f) else 0 :=
      (tsum_subtype {f | good f ∧ y f root = pin} (fun f => B (y f))).trans
        (tsum_congr fun f => by
          by_cases hp : good f ∧ y f root = pin <;> simp [Set.indicator, hp])
    rw [← he]
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj (fun x => B x.val)
  calc
    _ ≤ ∑ f, ∑ U, C * major f U := Finset.sum_le_sum fun f _ =>
      Finset.sum_le_sum fun U _ => hrow f U
    _ = C * ∑ root : Fin m,
        ∑ f, if good f then (if y f root = pin then B (y f) else 0) else 0 := by
      simp only [← Finset.mul_sum]
      congr 1
      have hg (f : Fin m → Fin (2*d)) :
          (∑ U, major f U) = ∑ root : Fin m,
            if good f then (if y f root = pin then B (y f) else 0) else 0 := by
        by_cases h : good f
        · simp only [major, h, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · simp only [major, h, false_and, ite_false, Finset.sum_const_zero]
      simp_rw [hg]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hassign i)

end TiltedIsing.Impl.RG.Packet3
