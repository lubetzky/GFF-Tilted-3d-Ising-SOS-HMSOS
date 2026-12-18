-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellAssembly
import TiltedIsing.Impl.Reference.PlaneRowsZero
import Mathlib.Tactic

/-! # Relabeling the graded plane shell on an embedded word family -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

universe u v w

variable {I : Fin 2 → Type u} {J : Fin 2 → Type v} {C : Fin 2 → Type w}

/-- Restrict the word data along a sectorwise label map. The geometric
coordinates of the restricted words are those of their images. -/
@[expose] def NativePositionWordLabels.pullback (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) : NativePositionWordLabels I where
  degree m i := A.degree m (e m i)
  colors m i := A.colors m (e m i)
  directions m i := A.directions m (e m i)
  even m i := A.even m (e m i)
  positive m i := A.positive m (e m i)

/-- Relabel a shell history along the input map, keeping the Taylor branch,
retained subset, and local contact labels. -/
@[expose] noncomputable def nativePositionShellLabelMap (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) {m : Fin 2} :
    NativePositionShellLabel (A.pullback e) (C := C) m →
      NativePositionShellLabel A (C := C) m
  | .carry i b => .carry (e m i) b
  | .wick r p K hK b => .wick r (fun k => e _ (p k)) K hK b
  | .contact i => .contact i

/-- The degree, ordered colors and derivative lists determine the word data. -/
theorem NativePositionWordLabels.eq_of_wordData {A B : NativePositionWordLabels I}
    (h : ∀ m i,
      (⟨A.degree m i, A.colors m i, A.directions m i⟩ :
        Σ f : ℕ, (Fin f → Bool × Bool) × (Fin f → List (Fin 2))) =
      ⟨B.degree m i, B.colors m i, B.directions m i⟩) : A = B := by
  cases A with
  | mk d c t he hp =>
    cases B with
    | mk d' c' t' he' hp' =>
      have hd : d = d' := funext fun m => funext fun i => congrArg Sigma.fst (h m i)
      subst d'
      have hc : c = c' := funext fun m => funext fun i =>
        congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp (h m i)).2)
      have ht : t = t' := funext fun m => funext fun i =>
        congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp (h m i)).2)
      subst c'
      subst t'
      rfl

/-- A shell history has identical outgoing field data after relabeling. -/
theorem nativePositionShellWordLabels_pullback (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) (contacts : NativePositionWordLabels C) :
    (nativePositionShellWordLabels A contacts).pullback
      (fun _ => nativePositionShellLabelMap A e) =
        nativePositionShellWordLabels (A.pullback e) contacts := by
  apply NativePositionWordLabels.eq_of_wordData
  intro m i
  cases i <;> rfl

/-- Relabeling respects the signed coefficient before any summation,
with the same geometry and divisors on the two families. -/
theorem nativePositionShellCoefficients_map_apply
    (A : NativePositionWordLabels J) (e : ∀ m, I m → J m)
    (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry) (d ζ : ℂ)
    (V : NativePositionWords A) (a : NativePositionWords contacts)
    {m : Fin 2} (l : NativePositionShellLabel (A.pullback e) (C := C) m) :
    HEq
      (nativePositionShellCoefficients A contacts G T d ζ V a m
        (nativePositionShellLabelMap A e l))
      (nativePositionShellCoefficients (A.pullback e) contacts G T d ζ
        (fun m i => V m (e m i)) a m l) := by
  cases l <;> rfl

/-- Injective input maps give injective maps of the signed shell labels. -/
theorem nativePositionShellLabelMap_injective (A : NativePositionWordLabels J)
    (e : ∀ m, I m → J m) (he : ∀ m, Function.Injective (e m)) (m : Fin 2) :
    Function.Injective (nativePositionShellLabelMap A e (C := C) (m := m)) := by
  intro x y h
  cases x <;> cases y <;> simp only [nativePositionShellLabelMap] at h
  all_goals try contradiction
  case carry.carry i b i' b' =>
    have hi := he m ((NativePositionShellLabel.carry.inj h).1)
    subst i'
    have hb := eq_of_heq ((NativePositionShellLabel.carry.inj h).2)
    subst b'
    rfl
  case wick.wick r p K hK b r' p' K' hK' b' =>
    have hr := (NativePositionShellLabel.wick.inj h).1
    subst r'
    have hp : p = p' := funext fun v => he _ (congrFun
      (eq_of_heq (NativePositionShellLabel.wick.inj h).2.1) v)
    subst p'
    have hSubset := eq_of_heq ((NativePositionShellLabel.wick.inj h).2.2.1)
    subst K'
    have hb := eq_of_heq ((NativePositionShellLabel.wick.inj h).2.2.2)
    subst b'
    rfl
  case contact.contact i i' =>
    cases NativePositionShellLabel.contact.inj h
    rfl

private theorem shellSubset_coefficient_zero {r m : ℕ}
    {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (G : NativePositionShellGeometry)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (d : Fin (r+1) → ℂ) (a : ℂ) (v : Fin (r+1)) (hv : V v = 0) :
    K.coefficient G root dirs keepSource V d a = 0 := by
  classical
  unfold NativePositionRetainedSubset.coefficient
  refine Finset.sum_eq_zero fun H _ => ?_
  unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
  rw [referenceUV_coefficientProduct_eq_zero_of_exists V v hv, pinnedHistoryPushforward_zero]

/-- A shell on an input supported in the image of a label map is supported
in the image of the induced shell map. Local contacts lie in the image. -/
theorem nativePositionShellCoefficients_eq_zero_off_range
    (A : NativePositionWordLabels J) (e : ∀ m, I m → J m)
    (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry) (d ζ : ℂ)
    (V : NativePositionWords A) (a : NativePositionWords contacts)
    (hV : ∀ m (l : J m), l ∉ Set.range (e m) → V m l = 0)
    {m : Fin 2} (l : NativePositionShellLabel A (C := C) m)
    (hl : l ∉ Set.range (nativePositionShellLabelMap A e (C := C) (m := m))) :
    nativePositionShellCoefficients A contacts G T d ζ V a m l = 0 := by
  classical
  cases l with
  | carry i b =>
    have hi : i ∉ Set.range (e m) := by
      rintro ⟨i', rfl⟩
      exact hl ⟨.carry i' b, rfl⟩
    unfold nativePositionShellCoefficients
    dsimp only
    rw [hV m i hi, smul_zero, NativePositionTrim.measure_zero, smul_zero]
    rfl
  | wick r p K hK b =>
    have hslot : ∃ v, p v ∉ Set.range (e (nativePositionTupleSector m v)) := by
      by_contra! h
      choose q hq using h
      have hqp : (fun v => e (nativePositionTupleSector m v) (q v)) = p := funext hq
      subst p
      exact hl ⟨.wick r q K hK b, rfl⟩
    obtain ⟨v, hv⟩ := hslot
    unfold nativePositionShellCoefficients
    dsimp only
    unfold NativePositionRetainedSubset.trimmedCoefficient
    rw [shellSubset_coefficient_zero K G _ _ _ _ _ _ v (hV _ _ hv),
      NativePositionTrim.measure_zero, smul_zero]
    rfl
  | contact i => exact (hl ⟨.contact i, rfl⟩).elim

end TiltedIsing.Impl.Reference.Packet7R1
