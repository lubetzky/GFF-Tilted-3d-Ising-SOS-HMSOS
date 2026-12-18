-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
public import TiltedIsing.Impl.Reference.PositionContactSlopeReadout
import TiltedIsing.Impl.Reference.PositionPlaneKineticSplit
import Mathlib.Tactic

/-! # Exchange of the two positions in plane quadratic contact extraction -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

local notation "QuadraticPositions" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

/-- Exchange the positions of the two exterior fields. -/
@[expose] def nativePositionQuadraticExchange (x : QuadraticPositions) : QuadraticPositions :=
  fun k => k.elim (fun i => x (.inl (Equiv.swap 0 1 i))) Fin.elim0

private theorem measurable_quadraticExchange : Measurable nativePositionQuadraticExchange := by
  refine Measurable.of_eval fun k => ?_
  obtain i | i := k
  · exact measurable_pi_apply _
  · exact i.elim0

/-- Exchanging the fields preserves the unsigned coincident test. -/
theorem nativePositionQuadraticContactP_map_swap
    (μ : VectorMeasure QuadraticPositions ℂ) [IsFiniteMeasure μ.variation] :
    nativePositionQuadraticContact nativePositionTrimGeometryP (μ.map nativePositionQuadraticExchange) =
      nativePositionQuadraticContact nativePositionTrimGeometryP μ := by
  rw [nativePositionQuadraticContact_plane_eq, nativePositionQuadraticContact_plane_eq,
    vectorMeasure_integral_one, vectorMeasure_integral_one,
    VectorMeasure.map_apply _ measurable_quadraticExchange MeasurableSet.univ, Set.preimage_univ]

/-- The first moment changes sign when the reference field and the
moving field are exchanged. The test uses the incoming plane displacement. -/
theorem nativePositionQuadraticSlopeContactP_map_swap
    (μ : VectorMeasure QuadraticPositions ℂ) (axis : Fin 2)
    (hμ : μ.Integrable (fun x : QuadraticPositions =>
      (nativePositionQuadraticComponent (x (.inl 1) - x (.inl 0)) axis : ℂ))) :
    nativePositionQuadraticSlopeContact nativePositionTrimGeometryP (μ.map nativePositionQuadraticExchange) axis =
      -nativePositionQuadraticSlopeContact nativePositionTrimGeometryP μ axis := by
  let f (x : QuadraticPositions) : ℂ :=
    (nativePositionQuadraticComponent (x (.inl 1) - x (.inl 0)) axis : ℂ)
  have hf : Measurable f := by
    unfold f nativePositionQuadraticComponent
    fin_cases axis
    · exact Complex.measurable_ofReal.comp
        ((measurable_fst.comp (measurable_pi_apply _)).sub
          (measurable_fst.comp (measurable_pi_apply _)))
    · exact Complex.measurable_ofReal.comp
        ((measurable_snd.comp (measurable_pi_apply _)).sub
          (measurable_snd.comp (measurable_pi_apply _)))
  have hneg : f ∘ nativePositionQuadraticExchange = fun x => -f x := by
    funext x
    simp only [Function.comp_apply, f, nativePositionQuadraticExchange, Sum.elim_inl,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    unfold nativePositionQuadraticComponent
    fin_cases axis <;> simp <;> ring
  have hcomp : μ.Integrable (f ∘ nativePositionQuadraticExchange) := hneg.symm ▸ hμ.neg
  rw [nativePositionQuadraticSlopeContact_plane_eq _ _ (hcomp.map hf.aestronglyMeasurable),
    nativePositionQuadraticSlopeContact_plane_eq _ _ hμ]
  change (∫ᵛ y, f y ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map nativePositionQuadraticExchange]) = _
  rw [VectorMeasure.integral_map measurable_quadraticExchange hf.aestronglyMeasurable hcomp]
  change (∫ᵛ x, (f ∘ nativePositionQuadraticExchange) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [hneg, VectorMeasure.integral_fun_neg]

private theorem quadraticSign_swap (β γ : Fin 2 → Bool × Bool)
    (hγ : γ 0 ≠ γ 1) (ds store : Fin 2 → List (Fin 2)) :
    nativePositionQuadraticContactSign (β ∘ Equiv.swap 0 1) γ
      (ds ∘ Equiv.swap 0 1) store = -nativePositionQuadraticContactSign β γ ds store := by
  have hcomp (α : Type) (f : Fin 2 → α) :
      (f ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = f := by
    funext i
    simp
  have hΓ : γ ∘ Equiv.swap 0 1 ≠ γ := by
    intro he
    exact hγ (by simpa using (congrFun he 0).symm)
  unfold nativePositionQuadraticContactSign
  change (if _ then _ else if β ∘ Equiv.swap 0 1 = γ then _ else
    if (β ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = γ then _ else _) = _
  simp only [hcomp, Function.comp_def] at *
  split_ifs <;> simp_all

private theorem quadraticOrder_swap (ds : Fin 2 → List (Fin 2)) :
    ordinaryJetOrder (ds ∘ Equiv.swap 0 1) = ordinaryJetOrder ds := by
  simp [ordinaryJetOrder, Fin.sum_univ_two, add_comm]

/-- The Wick sign of a transposition cancels the exchange of the two
occurrences in a plane contact with a derivative. -/
theorem nativePositionQuadraticSlopeAmplitudeP_exchange
    (β γ : Fin 2 → Bool × Bool) (hγ : γ 0 ≠ γ 1) (axis : Fin 2)
    (ds : Fin 2 → List (Fin 2)) (tr : NativePositionTrim 2 0 ds)
    (tr' : NativePositionTrim 2 0 (ds ∘ Equiv.swap 0 1))
    (μ : VectorMeasure QuadraticPositions ℂ) [IsFiniteMeasure μ.variation]
    (hμ : ∀ a, μ.Integrable (fun x : QuadraticPositions =>
      (nativePositionQuadraticComponent (x (.inl 1) - x (.inl 0)) a : ℂ))) :
    nativePositionContactAmplitude (m := 0) tr' nativePositionTrimGeometryP
      (β ∘ Equiv.swap 0 1) 1 ((-1 : ℝ) • μ.map nativePositionQuadraticExchange) (.inl (γ, some (1, axis))) =
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
      β 1 μ (.inl (γ, some (1, axis))) := by
  rw [nativePositionQuadraticContactAmplitudeP_smul]
  have horder := quadraticOrder_swap ds
  have hsign (a : Fin 2) :
      nativePositionQuadraticContactSign (β ∘ Equiv.swap 0 1) γ
        (nativePositionQuadraticContactDirs (some (1, a)))
        (nativePositionQuadraticContactDirs (some (1, axis))) =
      nativePositionQuadraticContactSign β γ
        (nativePositionQuadraticContactDirs (some (1, a)))
        (nativePositionQuadraticContactDirs (some (1, axis))) := by
    rw [nativePositionQuadraticContactSign_second, nativePositionQuadraticContactSign_second]
    simp only [Function.comp_def, Equiv.swap_apply_self]
    by_cases h : β = γ <;> by_cases h' : (fun i => β (Equiv.swap 0 1 i)) = γ <;>
      simp [h, h']
  have hkeep (a : Fin 2) := nativePositionQuadraticSlopeContactP_map_swap μ a (hμ a)
  have hconstant := nativePositionQuadraticContactP_map_swap μ
  have hn (col : Fin 2 → Bool × Bool) :
      nativePositionQuadraticContactSign col γ (nativePositionQuadraticContactDirs none)
        (nativePositionQuadraticContactDirs (some (1, axis))) = 0 :=
    nativePositionQuadraticContactSign_nil_some col γ (1, axis)
  have hswap := quadraticSign_swap β γ hγ ds
    (nativePositionQuadraticContactDirs (some (1, axis)))
  have formula (d : Fin 2 → List (Fin 2)) (trim : NativePositionTrim 2 0 d)
      (col : Fin 2 → Bool × Bool) (ν : VectorMeasure QuadraticPositions ℂ) :
      nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP col 1 ν
        (.inl (γ, some (1, axis))) =
        ((trim.contactAmplitudes nativePositionTrimGeometryP ν).map fun (d', c) =>
          nativePositionQuadraticContactSign col γ d'
            (nativePositionQuadraticContactDirs (some (1, axis))) * c).sum := by
    unfold nativePositionContactAmplitude
    have hd : nativePositionLocalWordLabels.degree 0 (.inl (γ, some (1, axis))) = 2 := rfl
    simp only [hd, dite_true, inv_one, one_pow, one_mul]
    rfl
  rw [formula, formula]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  cases tr <;> cases tr' <;> simp only [NativePositionTrim.contactAmplitudes, List.map_nil,
    List.map_cons, List.sum_nil, List.sum_cons] <;>
    first | omega | (try simp only [hn, hsign, hkeep, hconstant, ← Function.comp_def, hswap]) <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
