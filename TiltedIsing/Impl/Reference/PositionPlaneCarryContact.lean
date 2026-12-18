-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneCarryCoefficient
public import TiltedIsing.Impl.Reference.PositionPlaneQuadraticSwap
import TiltedIsing.Impl.Reference.PositionPlaneQuadraticReanchor
import TiltedIsing.Impl.Reference.PositionPlaneKineticSplit
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import Mathlib.Tactic

/-! # The quadratic slope of the ordinary plane carry -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem finTwo_perm_eq (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
  generalize h₀ : π 0 = a at hne
  generalize h₁ : π 1 = b at hne
  fin_cases a <;> fin_cases b
  · exact (hne rfl).elim
  · left
    exact Equiv.ext (fun i => by fin_cases i <;> assumption)
  · right
    exact Equiv.ext (fun i => by fin_cases i <;> simpa)
  · exact (hne rfl).elim

private theorem contact_eq_of_reindex {t n : ℕ} (ht : t = n) (hn : n = 2)
    (π : Equiv.Perm (Fin t)) (pin : Fin t ⊕ Fin 0)
    (β : Fin n → Bool × Bool) (ds : Fin n → List (Fin 2))
    (tr : NativePositionTrim n 0 ds)
    (tr' : NativePositionTrim t 0 (fun a => ds (Fin.cast ht (π a))))
    (μ : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hμ : ∀ a b axis, μ.Integrable (fun x =>
      (nativePositionQuadraticComponent (x (.inl b) - x (.inl a)) axis : ℂ)))
    (γ : Fin 2 → Bool × Bool) (hγ : γ 0 ≠ γ 1) (axis : Fin 2) :
    let out (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) (k : Fin t ⊕ Fin 0) :=
      k.elim (fun a => y (.inl (Fin.cast ht (π a)))) Fin.elim0
    nativePositionContactAmplitude (m := 0) tr' nativePositionTrimGeometryP
      (fun a => β (Fin.cast ht (π a))) 1
      ((π.sign : ℂ) • μ.map (referenceUV_reanchor pin ∘ out)) (.inl (γ, some (1, axis))) =
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β
      1 μ (.inl (γ, some (1, axis))) := by
  subst t
  subst n
  intro out
  have hout : Measurable out := by
    refine Measurable.of_eval fun k => ?_
    obtain a | a := k
    · exact measurable_pi_apply _
    · exact a.elim0
  have hp := referenceUV_reanchor_measurable (G := ℝ × ℝ) pin
  have hmap : μ.map (referenceUV_reanchor pin ∘ out) =
      (μ.map out).map (referenceUV_reanchor pin) := by
    ext s hs
    rw [VectorMeasure.map_apply _ (hp.comp hout) hs, VectorMeasure.map_apply _ hp hs,
      VectorMeasure.map_apply _ hout (hp hs), Set.preimage_comp]
  rw [hmap]
  obtain rfl | rfl := finTwo_perm_eq π
  · have houtId : out = id := by
      funext x k
      obtain k | k := k
      · rfl
      · exact k.elim0
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul, houtId,
      VectorMeasure.map_id]
    change NativePositionTrim 2 0 ds at tr'
    have htrim : tr' = tr := by
      cases tr' <;> cases tr <;> first | rfl | omega
    rw [htrim]
    exact nativePositionQuadraticContactAmplitudeP_map_reanchor tr pin β 1 μ γ (some (1, axis))
  · have houtSwap : out = nativePositionQuadraticExchange := rfl
    simp only [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, houtSwap]
    rw [show (-1 : ℂ) • (μ.map nativePositionQuadraticExchange).map
        (referenceUV_reanchor pin) = (-1 : ℝ) • (μ.map nativePositionQuadraticExchange).map
          (referenceUV_reanchor pin) by rw [neg_one_smul, neg_one_smul],
      nativePositionQuadraticContactAmplitudeP_smul,
      nativePositionQuadraticContactAmplitudeP_map_reanchor,
      ← nativePositionQuadraticContactAmplitudeP_smul]
    exact nativePositionQuadraticSlopeAmplitudeP_exchange β γ hγ axis ds tr tr' μ (hμ 0 1)

/-- An uncontracted single ordinary vertex contributes the incoming
quadratic slope. Reordering and pinning its surviving occurrences
preserves the signed readout. -/
theorem NativePositionRetainedSubset.slope_plane_oneVertex_of_pairs_eq_zero
    {f : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (he : Even (f 0)) (hpos : 0 < f 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (hU : ∀ a b axis, (U 0).Integrable (fun x =>
      (nativePositionQuadraticComponent (x (.inl b) - x (.inl a)) axis : ℂ)))
    (γ : Fin 2 → Bool × Bool) (hγ : γ 0 ≠ γ 1) (axis : Fin 2) :
    nativePositionContactAmplitude (m := 0) (K.trim dirs (by decide)) nativePositionTrimGeometryP
      K.colors 1 (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs Fin.elim0 U
        (fun _ => 1) 1) (.inl (γ, some (1, axis))) =
    nativePositionContactAmplitude (m := 0)
      (nativePositionTrimOfPositive (dirs 0) he hpos (by decide)) nativePositionTrimGeometryP
      (β 0) 1 (U 0) (.inl (γ, some (1, axis))) := by
  classical
  have hd : K.degree = f 0 := by
    rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK 0]
    simp
  by_cases hn : f 0 = 2
  · obtain ⟨π, hsign, hπ⟩ := K.wickSign_plane_oneVertex_of_pairs_eq_zero hK hd
    have hβ : K.colors = fun a => β 0 (Fin.cast hd (π a)) := by
      funext a
      rw [← hπ]
      unfold NativePositionRetainedSubset.colors
      generalize K.pick (.inr (.inr a)) = p
      obtain ⟨i, k⟩ := p
      obtain rfl := Fin.eq_zero i
      rfl
    have hdirs : K.directions dirs = fun a => dirs 0 (Fin.cast hd (π a)) := by
      funext a
      rw [← hπ]
      unfold NativePositionRetainedSubset.directions
      generalize K.pick (.inr (.inr a)) = p
      obtain ⟨i, k⟩ := p
      obtain rfl := Fin.eq_zero i
      rfl
    have hrow := K.coefficient_plane_oneVertex_of_pairs_eq_zero hK D g j dirs U
    dsimp only at hrow
    simp only [hsign, hπ] at hrow
    rw [hrow, hβ]
    let out (y : (Fin (f 0) ⊕ Fin 0) → ℝ × ℝ) (k : Fin K.degree ⊕ Fin 0) :=
      k.elim (fun a => y (.inl (Fin.cast hd (π a)))) Fin.elim0
    let pin : Fin K.degree ⊕ Fin 0 := .inl ⟨0, K.degree_pos⟩
    let ν := (π.sign : ℂ) • (U 0).map (referenceUV_reanchor pin ∘ out)
    let col := fun a => β 0 (Fin.cast hd (π a))
    let l : NativePositionLocalLabel 0 := .inl (γ, some (1, axis))
    change nativePositionContactAmplitude (K.trim dirs (by decide)) nativePositionTrimGeometryP
      col 1 ν l = _
    have transport {d d' : Fin K.degree → List (Fin 2)} (h : d = d')
        (tr : NativePositionTrim K.degree 0 d) :
        nativePositionContactAmplitude (h ▸ tr : NativePositionTrim K.degree 0 d')
            nativePositionTrimGeometryP col 1 ν l =
          nativePositionContactAmplitude tr nativePositionTrimGeometryP col 1 ν l := by
      subst d'
      rfl
    rw [← transport hdirs]
    exact contact_eq_of_reindex hd hn π pin (β 0) (dirs 0) _ _ (U 0) hU γ hγ axis
  · have hn' : K.degree ≠ 2 := fun h => hn (hd.symm.trans h)
    have hlabel : nativePositionLocalWordLabels.degree 0 (.inl (γ, some (1, axis))) = 2 := rfl
    simp only [nativePositionContactAmplitude, hlabel, hn, hn', dite_false]

end TiltedIsing.Impl.Reference.Packet7R1
