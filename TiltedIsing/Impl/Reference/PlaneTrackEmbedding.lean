-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneGradedEmbedding
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import Mathlib.Tactic

/-! # Zero extension through the prescribed signed plane recursion -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

universe u

/-- A zero extension identifies every input label with an image label of
the same graded word. Coefficients away from the image vanish. -/
structure NativePositionWordExtension {I J : Fin 2 → Type*}
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (U : NativePositionWords A) (V : NativePositionWords B) where
  label : ∀ m, I m → J m
  injective : ∀ m, Function.Injective (label m)
  wordData : B.pullback label = A
  coefficient : HEq (fun m i => V m (label m i)) U
  offRange : ∀ m i, i ∉ Set.range (label m) → V m i = 0

private theorem heq_words_of_apply {I : Fin 2 → Type*}
    {A B : NativePositionWordLabels I} (h : A = B)
    (U : NativePositionWords A) (V : NativePositionWords B)
    (hUV : ∀ m i, HEq (U m i) (V m i)) : HEq U V := by
  subst B
  exact heq_of_eq (funext fun m => funext fun i => eq_of_heq (hUV m i))

/-- Zero extension commutes with the signed shell coefficients for fixed
geometry, field factors and prescribed local contacts. -/
noncomputable def NativePositionWordExtension.shell
    {I J C : Fin 2 → Type*} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    {U : NativePositionWords A} {V : NativePositionWords B}
    (ext : NativePositionWordExtension U V) (contacts : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry) (d ζ : ℂ)
    (a : NativePositionWords contacts) :
    NativePositionWordExtension
      (nativePositionShellCoefficients A contacts G T d ζ U a)
      (nativePositionShellCoefficients B contacts G T d ζ V a) := by
  obtain ⟨e, he, hData, hCoefficients, hSupport⟩ := ext
  subst A
  have hU : (fun m i => V m (e m i)) = U := eq_of_heq hCoefficients
  subst U
  refine ⟨fun _ => nativePositionShellLabelMap B e,
    nativePositionShellLabelMap_injective B e he,
    nativePositionShellWordLabels_pullback B e contacts, ?_, ?_⟩
  · refine heq_words_of_apply (nativePositionShellWordLabels_pullback B e contacts) _ _ ?_
    exact fun _ i => nativePositionShellCoefficients_map_apply B e contacts G T d ζ V a i
  · exact fun _ i hi =>
      nativePositionShellCoefficients_eq_zero_off_range B e contacts G T d ζ V a hSupport i hi

/-- At the comparison cut the first ordinary seed is embedded in the
left summand and extended by zero. -/
noncomputable def NativePositionWordExtension.left
    {I J : Fin 2 → Type*} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (U : NativePositionWords A) :
    NativePositionWordExtension U (nativePositionSumWords U (0 : NativePositionWords B)) where
  label _ := Sum.inl
  injective _ := Sum.inl_injective
  wordData := by cases A; rfl
  coefficient := HEq.rfl
  offRange m i hi := by
    cases i with
    | inl x => exact (hi ⟨x, rfl⟩).elim
    | inr y => rfl

/-- At the comparison cut the second ordinary seed is embedded in the
right summand and extended by zero. -/
noncomputable def NativePositionWordExtension.right
    {I J : Fin 2 → Type*} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (V : NativePositionWords B) :
    NativePositionWordExtension V (nativePositionSumWords (0 : NativePositionWords A) V) where
  label _ := Sum.inr
  injective _ := Sum.inr_injective
  wordData := by cases B; rfl
  coefficient := HEq.rfl
  offRange m i hi := by
    cases i with
    | inl x => rfl
    | inr y => exact (hi ⟨y, rfl⟩).elim

/-- At every receiving depth the prescribed ordinary track on the larger
grading is the zero extension of the original signed ordinary track. -/
noncomputable def NativePositionWordExtension.prescribedTrack
    {base wide : Σ I : Fin 2 → Type, NativePositionWordLabels I}
    {U : NativePositionWords base.2} {V : NativePositionWords wide.2}
    (ext : NativePositionWordExtension U V)
    (D : AdaptedInfraredCutoffData) (j₀ : ℕ)
    (entry : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)) :
    ∀ n, NativePositionWordExtension
      (nativePositionPlanePrescribedTrack base D j₀ U entry n)
      (nativePositionPlanePrescribedTrack wide D j₀ V entry n)
  | 0 => ext
  | n+1 => (ext.prescribedTrack D j₀ entry n).shell nativePositionLocalWordLabels
      (nativePositionShellGeometryPAtRatio D (j₀+n) (entry n).1) nativePositionTrimGeometryP
      (1 + (entry n).1) (entry n).2.1
      (nativePositionContactAtoms nativePositionLocalWordLabels (entry n).2.2)

/-- Combining the ordinary sector of one embedding and the marked sector
of another preserves a zero extension of the joined column. -/
noncomputable def NativePositionWordExtension.column
    {I J K L : Fin 2 → Type u}
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    {C : NativePositionWordLabels K} {E : NativePositionWordLabels L}
    {U : NativePositionWords A} {V : NativePositionWords B}
    {X : NativePositionWords C} {Y : NativePositionWords E}
    (ordinary : NativePositionWordExtension U V) (marked : NativePositionWordExtension X Y) :
    NativePositionWordExtension
      (nativeColumnWords A C (U 0) (X 1)) (nativeColumnWords B E (V 0) (Y 1)) := by
  obtain ⟨e, he, hA, hU, hV⟩ := ordinary
  obtain ⟨f, hf, hC, hX, hY⟩ := marked
  subst A
  subst C
  have hu := eq_of_heq hU
  have hx := eq_of_heq hX
  subst U
  subst X
  let ef : ∀ m, nativeColumnSectorIndex (I 0) (K 1) m →
      nativeColumnSectorIndex (J 0) (L 1) m :=
    Fin.cases (motive := fun m => nativeColumnSectorIndex (I 0) (K 1) m →
      nativeColumnSectorIndex (J 0) (L 1) m) (e 0) (fun _ => f 1)
  have hData : (nativeColumnLabels B E).pullback ef =
      nativeColumnLabels (B.pullback e) (E.pullback f) := by
    apply NativePositionWordLabels.eq_of_wordData
    intro m
    fin_cases m <;> intro l <;> rfl
  refine ⟨ef, ?_, hData, heq_words_of_apply hData _ _ ?_, ?_⟩
  · intro m
    fin_cases m
    · exact he 0
    · exact hf 1
  · intro m
    fin_cases m <;> intro l <;> rfl
  · intro m
    fin_cases m
    · exact hV 0
    · exact hY 1

/-- Supplying the same birth atom on the original and the larger grading
preserves zero extension of the ordinary sector. -/
noncomputable def NativePositionWordExtension.birthSeed
    {I J : Fin 2 → Type u} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    {U : NativePositionWords A} {V : NativePositionWords B}
    (ordinary : NativePositionWordExtension U V) (χ : Bool) (a : ℂ) :
    NativePositionWordExtension
      (nativeColumnWords A (nativeSeedLabels A χ) (U 0) ((nativeSeedWords A χ (U 0) a) 1))
      (nativeColumnWords B (nativeSeedLabels B χ) (V 0) ((nativeSeedWords B χ (V 0) a) 1)) := by
  obtain ⟨e, he, hA, hU, hV⟩ := ordinary
  subst A
  have hu := eq_of_heq hU
  subst U
  let ef : ∀ m, nativeColumnSectorIndex (I 0) PUnit m → nativeColumnSectorIndex (J 0) PUnit m :=
    Fin.cases (motive := fun m => nativeColumnSectorIndex (I 0) PUnit m →
      nativeColumnSectorIndex (J 0) PUnit m) (e 0) (fun _ => id)
  have hData : (nativeColumnLabels B (nativeSeedLabels B χ)).pullback ef =
      nativeColumnLabels (B.pullback e) (nativeSeedLabels (B.pullback e) χ) := by
    apply NativePositionWordLabels.eq_of_wordData
    intro m
    fin_cases m <;> intro l <;> rfl
  refine ⟨ef, ?_, hData, heq_words_of_apply hData _ _ ?_, ?_⟩
  · intro m
    fin_cases m
    · exact he 0
    · exact Function.injective_id
  · intro m
    fin_cases m <;> intro l <;> rfl
  · intro m
    fin_cases m
    · exact hV 0
    · intro l hl
      exact (hl ⟨l, rfl⟩).elim

/-- The original birth column embeds in a larger ordinary grading at
all lags, for the same prescribed ratios and birth amplitude. -/
noncomputable def NativePositionWordExtension.birthTrack
    {ord wide : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I}
    {U : ∀ j, NativePositionWords (ord j).2}
    {V : ∀ j, NativePositionWords (wide j).2}
    (ext : ∀ j, NativePositionWordExtension (U j) (V j))
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ) (z : ℕ → ℂ) (a : ℂ) :
    ∀ n, NativePositionWordExtension
      (nativePositionPlaneBirthTrackOn ord D χ t U z a n)
      (nativePositionPlaneBirthTrackOn wide D χ t V z a n)
  | 0 => (ext t).birthSeed χ a
  | n+1 => (ext (t+(n+1))).column
      ((NativePositionWordExtension.birthTrack ext D χ t z a n).shell nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n))) nativePositionTrimGeometryP
        (1 + z (t+n)) 1 (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)))

end TiltedIsing.Impl.Reference.Packet7R1
