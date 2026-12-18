-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneCarryCoefficient
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout

/-! # Signed quartic carry on the plane -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem quarticContactSign_comp
    (β : Fin 4 → Bool × Bool) (π : Equiv.Perm (Fin 4)) :
    nativePositionQuarticContactSign (β ∘ π) nativePositionLocalQuarticColors =
      nativePositionQuarticContactSign β nativePositionLocalQuarticColors * (π.sign : ℂ) := by
  classical
  simp only [nativePositionQuarticContactSign, ite_true]
  rw [← Equiv.sum_comp (Equiv.mulRight π), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hEq : β ∘ π = nativePositionLocalQuarticColors ∘ ((Equiv.mulRight π) σ) ↔
      β = nativePositionLocalQuarticColors ∘ σ := by
    change β ∘ π = (nativePositionLocalQuarticColors ∘ σ) ∘ π ↔ _
    exact ⟨fun h => funext fun i => by simpa using congrFun h (π.symm i),
      fun h => congrArg (fun f : Fin 4 → Bool × Bool => f ∘ π) h⟩
  rw [if_congr hEq rfl rfl]
  split_ifs
  · change (((σ * π).sign : ℤ) : ℂ) = _
    simp only [map_mul, Units.val_mul, Int.cast_mul]
  · rw [zero_mul]

private theorem quarticContact_eq_of_reindex {t n : ℕ} (ht : t = n) (hn : n = 4)
    (π : Equiv.Perm (Fin t)) (pin : Fin t ⊕ Fin 0)
    (β : Fin n → Bool × Bool) (d : Fin n → List (Fin 2))
    (tr : NativePositionTrim t 0 (fun a => d (Fin.cast ht (π a))))
    (tr₀ : NativePositionTrim n 0 d)
    (μ : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let out (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) (k : Fin t ⊕ Fin 0) :=
      k.elim (fun a => y (.inl (Fin.cast ht (π a)))) Fin.elim0
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
        (fun a => β (Fin.cast ht (π a))) 1
        ((π.sign : ℂ) • μ.map (referenceUV_reanchor pin ∘ out)) (.inr nativePositionLocalQuarticColors) =
      nativePositionContactAmplitude (m := 0) tr₀ nativePositionTrimGeometryP β 1 μ
        (.inr nativePositionLocalQuarticColors) := by
  subst t n
  intro out
  have hMeas : Measurable out := Measurable.of_eval fun k => by
    cases k with
    | inl i => exact measurable_pi_apply _
    | inr i => exact i.elim0
  have hOrder : ordinaryJetOrder (fun a => d (Fin.cast rfl (π a))) = ordinaryJetOrder d := by
    exact Equiv.sum_comp π (fun a => (d a).length)
  simp only [nativePositionContactAmplitude_canonical_quartic, hOrder,
    nativePositionTrimFirstContact, nativePositionTrimGeometryP, AddMonoidHom.id_apply,
    inv_one, one_pow, one_mul]
  split_ifs
  · rw [smul_apply, VectorMeasure.map_apply _
      ((referenceUV_reanchor_measurable (G := ℝ × ℝ) pin).comp hMeas) MeasurableSet.univ,
      Set.preimage_univ, smul_eq_mul]
    change nativePositionQuarticContactSign (β ∘ π) nativePositionLocalQuarticColors *
      ((π.sign : ℂ) * μ Set.univ) = _
    rw [quarticContactSign_comp, mul_assoc, ← mul_assoc (π.sign : ℂ)]
    have hSign : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    rw [hSign, one_mul]
  · rfl

/-- The uncontracted one-vertex plane row and the incoming word give the
same quartic contact. The permutation sign cancels the coefficient sign
and reanchoring preserves the total mass. -/
theorem NativePositionRetainedSubset.quartic_plane_oneVertex_of_pairs_eq_zero
    {f : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (he : Even (f 0)) (hpos : 0 < f 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    nativePositionContactAmplitude (m := 0) (K.trim dirs (by decide)) nativePositionTrimGeometryP
      K.colors 1 (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs Fin.elim0 U
        (fun _ => 1) 1) (.inr nativePositionLocalQuarticColors) =
    nativePositionContactAmplitude (m := 0)
      (nativePositionTrimOfPositive (dirs 0) he hpos (by decide)) nativePositionTrimGeometryP
      (β 0) 1 (U 0) (.inr nativePositionLocalQuarticColors) := by
  classical
  have hd : K.degree = f 0 := by
    rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK 0]
    simp
  by_cases hn : f 0 = 4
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
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    change nativePositionContactAmplitude (K.trim dirs (by decide)) nativePositionTrimGeometryP
      col 1 ν lab = _
    have transport {d d' : Fin K.degree → List (Fin 2)} (h : d = d')
        (tr : NativePositionTrim K.degree 0 d) :
        nativePositionContactAmplitude (m := 0) (h ▸ tr : NativePositionTrim K.degree 0 d')
            nativePositionTrimGeometryP col 1 ν lab =
          nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP col 1 ν lab := by
      subst d'
      rfl
    rw [← transport hdirs]
    exact quarticContact_eq_of_reindex hd hn π pin (β 0) (dirs 0) _ _ (U 0)
  · have hn' : K.degree ≠ 4 := fun h => hn (hd.symm.trans h)
    have hlabel : nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) = 4 :=
      rfl
    simp only [nativePositionContactAmplitude, hlabel, hn, hn', dite_false]

end TiltedIsing.Impl.Reference.Packet7R1
