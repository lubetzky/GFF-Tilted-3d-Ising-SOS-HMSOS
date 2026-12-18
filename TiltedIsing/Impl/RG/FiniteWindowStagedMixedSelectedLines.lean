-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedParentLinePrices
import TiltedIsing.Impl.RG.FiniteWindowStagedOrdinaryParentLines

/-! # Selected-line mass with several fixed direction vertices -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- A variable shift at every ordinary vertex, keeping the other vertices
at their input positions. -/
@[expose] noncomputable def stagedOrdinaryShift {p : ℕ} {V G : Type*} [Zero G]
    (o : Fin p ↪ V) (x : Fin p → G) (v : V) : G := by
  classical
  exact if h : v ∈ Set.range o then x ((Equiv.ofInjective o o.injective).symm ⟨v, h⟩) else 0

private theorem stagedOrdinaryShift_child {p : ℕ} {V G : Type*} [Zero G]
    (o : Fin p ↪ V) (x : Fin p → G) (i : Fin p) : stagedOrdinaryShift o x (o i) = x i := by
  classical
  unfold stagedOrdinaryShift
  rw [dite_eq_left (Set.mem_range_self i)]
  exact congrArg x ((Equiv.ofInjective o o.injective).symm_apply_apply i)

/-- Ordinary parent lines are integrated at their Haar price, and every
other selected line is bounded pointwise at the same derivative order.
The endpoints and selected line labels are kept in their original order. -/
theorem stagedMixedSelectedLines_lintegral_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        let T := (packet7InitialRadius D / 2) * L
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        ‖z‖ ≤ 1 / 2 → 1 ≤ r * L →
        ∀ {nv q p : ℕ} (o : Fin p ↪ Fin nv) (e : Fin p ↪ Fin q)
          (b w : Fin q → Fin nv) (parent : Fin p → Fin nv) (rank : Fin nv → ℕ),
          (∀ a, rank (parent a) < rank (o a)) →
          (∀ a, (b (e a) = o a ∧ w (e a) = parent a) ∨
            (b (e a) = parent a ∧ w (e a) = o a)) →
          ∀ (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d f : Fin q → List (Fin 2)),
          let k (l : Fin q) := (d l).length + (f l).length
          (∀ l, k l ≤ 4) →
          let shift (x : Fin p → ReferenceUVSquareTorus T) (v : Fin nv) :=
            referenceUV_squareCellLift T (stagedOrdinaryShift o x v)
          let C (x : Fin p → ReferenceUVSquareTorus T) :=
            torusCovarianceAtRatio D z j L χ ψ (fun l => u l + shift x (b l))
              (fun l => v l + shift x (w l)) d f
          (∫⁻ x : Fin p → ReferenceUVSquareTorus T, ∏ l, ‖C x l l‖ₑ
            ∂Measure.pi (fun _ : Fin p => volume)) ≤
            (∏ l ∈ Finset.univ.filter (fun l => l ∉ Set.range e),
              ENNReal.ofReal (((384 / Real.pi ^ 2) * r) * (2 * r) ^ k l)) *
            ∏ a, ENNReal.ofReal (B * r ^ k (e a) / r) := by
  classical
  obtain ⟨B, hB, hHaar⟩ := stagedOrdinaryLine_lintegral_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL D r T hz hSide nv q p o e b w parent rank hRank hEnds χ ψ u v d f k hk shift C
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let G := ReferenceUVSquareTorus T
  let μ : Measure G := volume
  letI ordinaryRightInvariant : μ.IsAddRightInvariant := by
    change ((volume : Measure (AddCircle T)).prod volume).IsAddRightInvariant
    infer_instance
  letI ordinaryNegInvariant : μ.IsNegInvariant := by
    constructor
    have hneg := Measure.measurePreserving_neg (volume : Measure (AddCircle T))
    exact (hneg.prod hneg).map_eq
  let M := Measure.pi (fun _ : Fin p => μ)
  let Q := Finset.univ.filter (fun l : Fin q => l ∈ Set.range e)
  let A := ∏ l ∈ Finset.univ.filter (fun l : Fin q => l ∉ Set.range e),
    ENNReal.ofReal (((384 / Real.pi ^ 2) * r) * (2 * r) ^ k l)
  let par (a : Fin p) : Option (Fin p) :=
    if h : parent a ∈ Set.range o then some ((Equiv.ofInjective o o.injective).symm ⟨parent a, h⟩) else none
  have hp (a a' : Fin p) (h : par a = some a') : rank (o a') < rank (o a) := by
    dsimp only [par] at h
    split at h
    · rename_i hMem
      have he := congrArg o (Option.some.inj h)
      change o ((Equiv.ofInjective o o.injective).symm ⟨parent a, hMem⟩) = o a' at he
      have hPar : o ((Equiv.ofInjective o o.injective).symm ⟨parent a, hMem⟩) = parent a :=
        congrArg Subtype.val ((Equiv.ofInjective o o.injective).apply_symm_apply ⟨parent a, hMem⟩)
      rw [hPar] at he
      rw [← he]
      exact hRank a
    · contradiction
  have hShift (x : Fin p → G) (a : Fin p) :
      stagedOrdinaryShift o x (parent a) = (par a).elim 0 x := by
    by_cases h : parent a ∈ Set.range o
    · simp only [stagedOrdinaryShift, par, dite_eq_left h, Option.elim_some]
    · simp only [stagedOrdinaryShift, par, dite_eq_right h, Option.elim_none]
  let off (a : Fin p) := referenceUV_toSquareTorus T (v (e a) - u (e a))
  let forward (a : Fin p) := decide (w (e a) = o a)
  let Δ (x : Fin p → G) (a : Fin p) :=
    if forward a then x a + (off a - (par a).elim 0 x) else (par a).elim 0 x + (off a - x a)
  let F (a : Fin p) (x : G) := ‖torusCovarianceAtRatio D z j L χ ψ
    (fun _ => 0) (fun _ => referenceUV_squareCellLift T x) d f (e a) (e a)‖ₑ
  have hF (a) : Measurable (F a) :=
    ((continuous_torusCovarianceAtRatio D z j hL χ ψ d f (e a) (e a)).measurable.comp
      (measurable_const.prodMk (Measurable.of_eval fun _ => referenceUV_squareCellLift_measurable T))).enorm
  have hToAdd (x y : ℝ × ℝ) :
      referenceUV_toSquareTorus T (x + y) =
        referenceUV_toSquareTorus T x + referenceUV_toSquareTorus T y := by
    exact Prod.ext (AddCircle.coe_add ..) (AddCircle.coe_add ..)
  have hToSub (x y : ℝ × ℝ) :
      referenceUV_toSquareTorus T (x - y) =
        referenceUV_toSquareTorus T x - referenceUV_toSquareTorus T y := by
    exact Prod.ext (AddCircle.coe_sub ..) (AddCircle.coe_sub ..)
  have hPos (x : Fin p → G) (a : Fin p) :
      referenceUV_toSquareTorus T ((v (e a) + shift x (w (e a))) -
          (u (e a) + shift x (b (e a)))) = Δ x a := by
    simp only [hToSub, hToAdd, shift, referenceUV_squareCellLift_quotient]
    rcases hEnds a with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · have hne : parent a ≠ o a := ne_of_lt (hRank a) ∘ congrArg rank
      rw [hb, hw, hShift, stagedOrdinaryShift_child]
      simp only [Δ, forward, hw, decide_eq_false_iff_not.mpr hne, Bool.false_eq_true,
        ite_false, off, hToSub]
      abel
    · rw [hb, hw, hShift, stagedOrdinaryShift_child]
      simp only [Δ, forward, hw, decide_true, ite_true, off, hToSub]
      abel
  have hPrice (x : Fin p → G) (a : Fin p) : ‖C x (e a) (e a)‖ₑ = F a (Δ x a) := by
    dsimp only [C]
    rw [stagedLine_enorm_eq_centralDisplacement D z j hL, hPos]
  have hQ : Q = Finset.univ.map e := by
    ext l
    simp [Q, Set.mem_range]
  have hPoint (x : Fin p → G) : ∏ l, ‖C x l l‖ₑ ≤ A * ∏ a, F a (Δ x a) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin q => l ∈ Set.range e)]
    rw [show (∏ l ∈ Q, ‖C x l l‖ₑ) = ∏ a, F a (Δ x a) from by
      rw [hQ, Finset.prod_map]
      exact Finset.prod_congr rfl fun a _ => hPrice x a]
    rw [mul_comm]
    refine mul_le_mul' (Finset.prod_le_prod fun l _ => ?_) le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (stagedDirectionLine_norm_le_atRatio D z j hL hz χ ψ _ _ d f l l)
  have hMeas : Measurable (fun x : Fin p → G => ∏ a, F a (Δ x a)) := by
    apply Finset.measurable_prod
    intro a _
    apply (hF a).comp
    have hm : Measurable (fun x : Fin p → G => (par a).elim 0 x) := by
      cases h : par a with
      | none => simpa [h] using (measurable_const : Measurable (fun _ : Fin p → G => (0 : G)))
      | some b => simpa [h] using (measurable_pi_apply b : Measurable fun x : Fin p → G => x b)
    cases h : forward a with
    | false =>
      simp only [Δ, h, Bool.false_eq_true, ite_false]
      exact hm.add (measurable_const.sub (measurable_pi_apply a))
    | true =>
      simp only [Δ, h, ite_true]
      exact (measurable_pi_apply a).add (measurable_const.sub hm)
  calc
    _ ≤ ∫⁻ x, A * ∏ a, F a (Δ x a) ∂M := lintegral_mono hPoint
    _ = A * ∏ a, ∫⁻ x, F a x ∂μ := by
      rw [lintegral_const_mul _ hMeas, stagedOrdinaryParentLines_lintegral μ par
        (rank ∘ o) hp off forward F hF]
    _ ≤ _ := mul_le_mul' le_rfl (Finset.prod_le_prod fun a _ =>
      hHaar i z j L hL hz hSide χ ψ d f (e a) (e a) (hk (e a)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
