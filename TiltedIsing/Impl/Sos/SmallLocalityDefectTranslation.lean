-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityTranslation
public import TiltedIsing.Impl.Sos.ActualLayerQuotientInverse

/-! # Translation of actual axis defects

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both the quotient support and the complete spin state
are translated. The no-bubble condition follows from the retained
vertical monotonicity, as for every actual SOS history defect.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Pullback translation on the direction-specific transverse quotient. -/
def sosLocalityAxisShift (i : Fin 3) (v : Cube) :
    AxisSquareTorus n Θ₁ Θ₂ i ≃ AxisSquareTorus n Θ₁ Θ₂ i :=
  Equiv.addRight (QuotientAddGroup.mk (axisPlanePoint i v))

/-- Direction-labelled quotient adjacency is translation invariant, including
small quotients in which different directions have the same endpoints. -/
theorem sosLocalityAxisShift_adj (i : Fin 3) (v : Cube)
    (q r : AxisSquareTorus n Θ₁ Θ₂ i) :
    AxisQuotientSqStarAdj i (sosLocalityAxisShift i v q) (sosLocalityAxisShift i v r) ↔
      AxisQuotientSqStarAdj i q r := by
  have hf : ∀ (v : Cube) (q r : AxisSquareTorus n Θ₁ Θ₂ i),
      AxisQuotientSqStarAdj i q r →
      AxisQuotientSqStarAdj i (sosLocalityAxisShift i v q) (sosLocalityAxisShift i v r) := by
    rintro w a b ⟨x,y,hx,hy,hxy⟩
    refine ⟨x + axisPlanePoint i w, y + axisPlanePoint i w, ?_, ?_, ?_⟩
    · simp [QuotientAddGroup.mk_add, hx, sosLocalityAxisShift]
    · simp [QuotientAddGroup.mk_add, hy, sosLocalityAxisShift]
    · simpa [SqStarAdj, Prod.ext_iff, Prod.add_def] using hxy
  constructor
  · intro h
    have hh := hf (-v) _ _ h
    simpa [sosLocalityAxisShift, show axisPlanePoint i (-v) = -axisPlanePoint i v from
      (axisProjection i).map_neg v] using hh
  · exact hf v q r

/-- The entire changed-fiber support is translated, rather than only a
chosen finite part of each sorting fiber. -/
theorem sosLocalitySpinShift_axisDefectSupport (i : Fin 3) (v : Cube)
    (σ τ : Cube → Bool) :
    axisDefectSupport i (sosLocalitySpinShift v σ) (sosLocalitySpinShift v τ) =
      (fun x => x + axisPlanePoint i v) ⁻¹' axisDefectSupport i σ τ := by
  ext x
  have hcoord (k : ℤ) :
      setCubeCoord (axisDefectSupport.axisFiberBase i x) i k + v =
        setCubeCoord (axisDefectSupport.axisFiberBase i (x + axisPlanePoint i v)) i
          (k + cubeCoord v i) := by
    fin_cases i <;> rfl
  have he : ∀ ρ : Cube → Bool,
      axisDefectSupport.axisFiber i (sosLocalitySpinShift v ρ) x =
      fun k => axisDefectSupport.axisFiber i ρ (x + axisPlanePoint i v) (k + cubeCoord v i) := by
    intro ρ; funext k
    exact congrArg ρ (hcoord k)
  change (_ ≠ _) ↔ (_ ≠ _)
  rw [he σ, he τ]
  constructor
  · intro h hn
    exact h (congrArg (fun f : ℤ → Bool => fun k => f (k + cubeCoord v i)) hn)
  · intro h hn
    apply h
    funext k
    have hk := congrFun hn (k - cubeCoord v i)
    simpa using hk

/-- Translate a genuine vertically monotone axis defect. Its reference,
actual support and full configuration are all translated together. -/
def sosLocalityAxisDefectShift {i : Fin 3} {τ : Cube → Bool}
    (v : Cube) (d : AxisTorusDefect n Θ₁ Θ₂ i τ)
    (hd : AntitoneIn 2 d.configuration) :
    AxisTorusDefect n Θ₁ Θ₂ i (sosLocalitySpinShift v τ) where
  configuration := sosLocalitySpinShift v d.configuration
  support := (sosLocalityAxisShift i v) ⁻¹' d.support
  periodicBubbleFree := by
    obtain ⟨M,hM⟩ := sosLocalitySpinShift_periodic v
      ⟨d.configuration, by obtain ⟨M,hM,_⟩ := d.periodicBubbleFree; exact ⟨M,hM⟩⟩
    exact ⟨M,hM,axisAntitoneIn2_isBubbleFree n Θ₁ Θ₂ M _
      (sosLocalitySpinShift_antitone v 2 _ hd)⟩
  tetrisImage := by
    funext c
    unfold sosLocalitySpinShift
    rw [tetris_translate i d.configuration
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _
        (Classical.choose_spec d.periodicBubbleFree).1 i), d.tetrisImage]
  supportLiftEq := by
    rw [sosLocalitySpinShift_axisDefectSupport, d.supportLiftEq]
    ext x
    change (QuotientAddGroup.mk (x + axisPlanePoint i v) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
        d.support ↔ QuotientAddGroup.mk x + QuotientAddGroup.mk (axisPlanePoint i v) ∈ d.support
    rw [QuotientAddGroup.mk_add]
  connected := by
    intro q r hq hr
    have hp := d.connected _ _ hq hr
    have hmap : ∀ a b,
        Relation.ReflTransGen
          (fun x y => x ∈ d.support ∧ y ∈ d.support ∧ AxisQuotientSqStarAdj i x y) a b →
        Relation.ReflTransGen
          (fun x y => sosLocalityAxisShift i v x ∈ d.support ∧
            sosLocalityAxisShift i v y ∈ d.support ∧ AxisQuotientSqStarAdj i x y)
          ((sosLocalityAxisShift i v).symm a) ((sosLocalityAxisShift i v).symm b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | @tail b c hbc hb ih =>
        apply ih.tail
        refine ⟨by simpa using hb.1, by simpa using hb.2.1, ?_⟩
        exact (sosLocalityAxisShift_adj i v _ _).mp (by simpa using hb.2.2)
    simpa using hmap _ _ hp

end
end TiltedIsing.Impl.Sos
end
