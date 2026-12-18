-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceContact
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceJointLaw
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceLawTranslation
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceVolumeTranslation
public import TiltedIsing.Impl.Transfer.PhysicalSosPalmWeights
public import TiltedIsing.Impl.Lozenge.CanonicalExtension
import Mathlib.Tactic
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # Common-volume orbit correspondence for physical interfaces

The common-volume and multiplicity clauses in the proof of
`prop:physical-interface-law#orbit-correspondence`,
the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical BigOperators

/-- Diagonal physical translations act on the actual unbounded interface by
the common cube translation `(k,k,k)`, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceDiagonalAction {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
  physicalInterfaceCubeTranslateAction (k,k,k) I

/-- The same diagonal translate followed by the common physical root convention. -/
def physicalInterfaceDiagonalRootAction {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : PhysicalInterfaceRoot n Θ₁ Θ₂ :=
  physicalInterfaceRootOf (physicalInterfaceDiagonalAction k I.1)

/-- The third-stage height commutes with physical cube translations. -/
theorem physicalInterfaceThirdStageHeight_cubeTranslate {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    physicalInterfaceThirdStageHeight (physicalInterfaceCubeTranslateAction v I) =
      physicalHmsosTranslate v (physicalInterfaceThirdStageHeight I) := by
  obtain ⟨K,hK,_⟩ := I.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have hτ := tetris_mem_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have hendsτ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K (tetris 2 I.1) hτ 2
  have hcomm : tetris 2 (physicalInterfaceCubeTranslate v I.1) =
      (fun c => tetris 2 I.1 (c-v)) := by
    funext c
    have ht := tetris_translate 2 I.1 hends (-v) c
    change tetris 2 (fun x => I.1 (x + -v)) c =
      tetris 2 I.1 (c + -v) at ht
    change tetris 2 (fun x => I.1 (x - v)) c = tetris 2 I.1 (c-v)
    convert ht using 1 <;> congr 1 <;> ext <;>
      simp [Prod.sub_def, Prod.add_def, sub_eq_add_neg]
  rw [physicalInterfaceThirdStageHeight, physicalInterfaceThirdStageHeight,
    physicalInterfaceCubeTranslateAction_val, hcomm]
  exact physicalInterface_columnHeight_cubeTranslate (tetris 2 I.1) hendsτ v

/-- The diagonal action increments common volume by `N₀`. -/
theorem physicalInterfaceThirdStageVolume_cubeTranslateDiagonal
    {n Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceThirdStageVolume n (physicalInterfaceDiagonalAction k I) -
      physicalInterfaceThirdStageVolume n I =
        (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ) * k := by
  change physicalInterfaceThirdStageVolume n
      (physicalInterfaceCubeTranslateAction (k,k,k) I) - _ = _
  rw [physicalInterfaceThirdStageVolume, physicalInterfaceThirdStageVolume,
    physicalInterfaceThirdStageHeight_cubeTranslate]
  have hperiod := physicalInterfaceThirdStageHeight_periodic I
  have h := volume_translation_charge n Θ₁ Θ₂
    (physicalInterfaceThirdStageHeight I) hperiod (k,k,k)
  push_cast at h ⊢
  nlinarith

/-- The fundamental strip for the vertical action on actual interfaces. -/
abbrev PhysicalInterfaceVerticalStrip (n Θ₁ Θ₂ : ℕ+) :=
  ChargeWindow (fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I) (((n : ℕ) : ℤ)^2)

/-- The fundamental strip for the diagonal action on actual interfaces. -/
abbrev PhysicalInterfaceDiagonalStrip (n Θ₁ Θ₂ : ℕ+) :=
  ChargeWindow (fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I)
      (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)

/-- One common volume strip for both physical and diagonal interface actions.
Its width is the product of the periods `n²` and `N₀`, hence a common multiple. -/
abbrev PhysicalInterfaceCommonVolumeStrip (n Θ₁ Θ₂ : ℕ+) :=
  ChargeWindow (fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I)
      ((((n : ℕ)^2 * ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)))) : ℕ) : ℤ)

/-- The common interface strip decomposes along vertical physical translates. -/
def physicalInterface_commonStripVerticalEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceCommonVolumeStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceVerticalStrip n Θ₁ Θ₂ ×
        Fin ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))) := by
  let V := fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I
  let a := fun k : ℤ => physicalInterfaceVerticalAction
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
  let d : ℕ := (n : ℕ)^2
  let e : ℕ := (n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))
  have hd : (0 : ℤ) < (d : ℤ) := by dsimp [d]; positivity
  have hV (k I) : V (a k I) = V I + (d : ℤ)*k := by
    have h := physicalInterfaceThirdStageVolume_vertical n I k
    dsimp [V,a,d] at h ⊢
    push_cast at h ⊢
    linarith
  have ha (k l I) : a k (a l I) = a (k+l) I :=
    physicalInterfaceVerticalAction_comp k l I
  have h0 I : a 0 I = I := physicalInterfaceVerticalAction_zero I
  simpa [PhysicalInterfaceCommonVolumeStrip, PhysicalInterfaceVerticalStrip,
    V, a, d, e, Nat.cast_mul, Nat.cast_pow, mul_comm] using
      (chargeWindowEquiv V a (d : ℤ) hd e hV ha h0)

/-- The same common interface strip decomposes along diagonal physical translates. -/
def physicalInterface_commonStripDiagonalEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceCommonVolumeStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ × Fin ((n : ℕ)^2) := by
  let V := fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I
  let a := fun k : ℤ => physicalInterfaceDiagonalAction
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
  let d : ℕ := (n : ℕ)^2
  let e : ℕ := (n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))
  have he : (0 : ℤ) < (e : ℤ) := by dsimp [e]; positivity
  have hV (k I) : V (a k I) = V I + (e : ℤ)*k := by
    have h := physicalInterfaceThirdStageVolume_cubeTranslateDiagonal I k
    dsimp [V,a,e] at h ⊢
    push_cast at h ⊢
    linarith
  have ha (k l I) : a k (a l I) = a (k+l) I := by
    apply Subtype.ext
    funext c
    change I.1 ((c-(k,k,k))-(l,l,l)) = I.1 (c-(k+l,k+l,k+l))
    have hc : (c-(k,k,k))-(l,l,l) = c-(k+l,k+l,k+l) := by
      ext <;> simp [Prod.sub_def] <;> ring
    exact congrArg I.1 hc
  have h0 I : a 0 I = I := by
    apply Subtype.ext
    funext c
    change I.1 (c-(0,0,0)) = I.1 c
    exact congrArg I.1 (by ext <;> simp [Prod.sub_def])
  simpa [PhysicalInterfaceCommonVolumeStrip, PhysicalInterfaceDiagonalStrip,
    V, a, d, e, Nat.cast_mul, Nat.cast_pow, mul_comm] using
      (chargeWindowEquiv V a (e : ℤ) he d hV ha h0)

/-- The interface histories whose third-stage volume lies in a half-open
common-volume window. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
abbrev PhysicalInterfaceVolumeWindow (n Θ₁ Θ₂ : ℕ+) (L : ℤ) :=
  ChargeWindow (fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I) L

/-- The diagonal SOS histories in the same kind of common-volume window.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
abbrev PhysicalInterfaceDiagonalVolumeWindow (n Θ₁ Θ₂ : ℕ+) (L : ℤ) :=
  ChargeWindow (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ =>
    physicalHmsosVolume n S.1) L

/-- The common-strip multiplicity statement for physical interface orbits.
The period is `n²`. -/
def physicalInterfaceStripMultiplicity (n Θ₁ Θ₂ : ℕ+) (m : ℕ) : Prop :=
  Nonempty (PhysicalInterfaceVolumeWindow n Θ₁ Θ₂
      (((n : ℕ) : ℤ)^2 * (m : ℤ)) ≃
    (PhysicalInterfaceVolumeWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) × Fin m))

/-- The common-strip multiplicity statement for diagonal histories. The
period is `N₀=n(n+Θ₁+Θ₂)`. -/
def physicalInterfaceDiagonalStripMultiplicity (n Θ₁ Θ₂ : ℕ+) (m : ℕ) : Prop :=
  Nonempty (PhysicalInterfaceDiagonalVolumeWindow n Θ₁ Θ₂
      (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) * (m : ℤ)) ≃
    (PhysicalInterfaceDiagonalVolumeWindow n Θ₁ Θ₂
      (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) × Fin m))

/-- A volume strip of width `n²` times `m` decomposes into a fundamental
physical-interface strip and exactly `m` translates, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterface_commonVolumeWindowEquiv (n Θ₁ Θ₂ : ℕ+) (m : ℕ) :
    PhysicalInterfaceVolumeWindow n Θ₁ Θ₂
        (((n : ℕ) : ℤ)^2 * (m : ℤ)) ≃
      PhysicalInterfaceVolumeWindow n Θ₁ Θ₂ (((n : ℕ) : ℤ)^2) × Fin m := by
  let V : UnboundedBubbleFreeInterface n Θ₁ Θ₂ → ℤ :=
    fun I => physicalInterfaceThirdStageVolume n I
  let a : ℤ → UnboundedBubbleFreeInterface n Θ₁ Θ₂ →
      UnboundedBubbleFreeInterface n Θ₁ Θ₂ :=
    fun k I => physicalInterfaceVerticalAction k I
  have hd : (0 : ℤ) < ((n : ℕ) : ℤ)^2 := by positivity
  have hV (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      V (a k I) = V I + ((n : ℕ) : ℤ)^2 * k := by
    have h := physicalInterfaceThirdStageVolume_vertical n I k
    dsimp [V, a]
    linarith
  have ha (k l : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      a k (a l I) = a (k+l) I := physicalInterfaceVerticalAction_comp k l I
  have h0 (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : a 0 I = I :=
    physicalInterfaceVerticalAction_zero I
  exact chargeWindowEquiv V a (((n : ℕ) : ℤ)^2) hd m hV ha h0

/-- A common-volume strip of width `N₀` times `m` decomposes into a
fundamental diagonal-history strip and exactly `m` diagonal translates.
Here `N₀=n(n+Θ₁+Θ₂)`, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterface_diagonalVolumeWindowEquiv (n Θ₁ Θ₂ : ℕ+) (m : ℕ) :
    PhysicalInterfaceDiagonalVolumeWindow n Θ₁ Θ₂
        (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) * (m : ℤ)) ≃
      PhysicalInterfaceDiagonalVolumeWindow n Θ₁ Θ₂
        (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) × Fin m := by
  let V := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1
  let a : ℤ → PhysicalSosHeightClass n Θ₁ Θ₂ → PhysicalSosHeightClass n Θ₁ Θ₂ :=
    fun k S => physicalSosHeightAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (k,k,k) S
  let d : ℤ := ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hV (k : ℤ) (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
      V (a k S) = V S + d*k := by
    have h := volume_translation_charge n Θ₁ Θ₂ S.1 S.2 (k,k,k)
    change physicalHmsosVolume n (physicalHmsosTranslate (k,k,k) S.1) -
      physicalHmsosVolume n S.1 = _ at h
    dsimp [V, a, physicalSosHeightAction, d]
    push_cast at h ⊢
    nlinarith
  have ha (k l : ℤ) (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
      a k (a l S) = a (k+l) S := by
    exact physicalSosHeightAction_comp (k,k,k) (l,l,l) S
  have h0 (S : PhysicalSosHeightClass n Θ₁ Θ₂) : a 0 S = S := by
    change physicalSosHeightAction (0,0,0) S = S
    exact physicalSosHeightAction_zero S
  simpa [PhysicalInterfaceDiagonalVolumeWindow, V, d] using
    (chargeWindowEquiv V a d hd m hV ha h0)

/-! **Statement — `prop:physical-interface-law#orbit-correspondence`**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statement:

```lean
theorem physicalInterface_orbitCorrespondence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ ψ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hψ : ψ ∈ gammaCompatible n Θ₁ Θ₂) :
    (∀ I : UnboundedBubbleFreeInterface n Θ₁ Θ₂,
      physicalInterfaceThirdStageVolume n I =
          rootingVolume n (physicalInterfaceThirdStageHeight I) ∧
        rootingVolume n (physicalInterfaceThirdStageHeight I) =
          rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) ∧
        rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) =
          rootingVolume n (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I))) ∧
    (Nonempty (PhysicalInterfaceCommonVolumeStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceVerticalStrip n Θ₁ Θ₂ ×
        Fin ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))))) ∧
    (Nonempty (PhysicalInterfaceCommonVolumeStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ × Fin ((n : ℕ)^2))) ∧
    (∀ I : UnboundedBubbleFreeInterface n Θ₁ Θ₂,
      interfacePerturbedWeight U β hn ψ hψ I =
        interfacePerturbedWeight U β hn φ hφ I) ∧
    (∀ I : UnboundedBubbleFreeInterface n Θ₁ Θ₂, ∀ k : ℤ,
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceVerticalAction k I) =
        interfacePerturbedWeight U β hn φ hφ I ∧
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceDiagonalAction k I) =
        interfacePerturbedWeight U β hn φ hφ I)
```

* `U`, `β`, `n`, `Θ₁`, `Θ₂`, and `hn` are the admissible perturbation, inverse temperature,
  fixed torus, and standing `3 ≤ n` regime.
* `φ hφ` and `ψ hψ` are the two auxiliary compatible matching references; the fourth clause
  states matching independence on the full unbounded interface carrier.
* The first clause identifies the volume of the interface with its third-stage height and the
  two SOS sorting volumes, on each actual interface.
* Both strip equivalences have the same source `PhysicalInterfaceCommonVolumeStrip`; its width
  is `n² N₀`, a common multiple. The first records the vertical action with volume increment
  `n²`; the second records the diagonal action with increment `N₀`.
* The final clause gives invariance of the actual area-plus-contact weight under both actions.
  `physicalInterfaceDiagonalRootAction` applies the common root convention after diagonal
  translation when a rooted representative is needed.
* The common strip lives on `UnboundedBubbleFreeInterface` in both cases; no SOS-only count is
  used. Source: the proof of Proposition 6.19 [`prop:physical-interface-law`].
-/
theorem physicalInterface_orbitCorrespondence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ ψ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (hψ : ψ ∈ gammaCompatible n Θ₁ Θ₂) :
    (∀ I : UnboundedBubbleFreeInterface n Θ₁ Θ₂,
      physicalInterfaceThirdStageVolume n I =
          rootingVolume n (physicalInterfaceThirdStageHeight I) ∧
        rootingVolume n (physicalInterfaceThirdStageHeight I) =
          rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) ∧
        rootingVolume n (physicalSosT2Height (physicalInterfaceThirdStageHeight I)) =
          rootingVolume n (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I))) ∧
    (Nonempty (PhysicalInterfaceCommonVolumeStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceVerticalStrip n Θ₁ Θ₂ ×
        Fin ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))))) ∧
    (Nonempty (PhysicalInterfaceCommonVolumeStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ × Fin ((n : ℕ)^2))) ∧
    (∀ I : UnboundedBubbleFreeInterface n Θ₁ Θ₂,
      interfacePerturbedWeight U β hn ψ hψ I =
        interfacePerturbedWeight U β hn φ hφ I) ∧
    (∀ I : UnboundedBubbleFreeInterface n Θ₁ Θ₂, ∀ k : ℤ,
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceVerticalAction k I) =
        interfacePerturbedWeight U β hn φ hφ I ∧
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceDiagonalAction k I) =
        interfacePerturbedWeight U β hn φ hφ I) := by
  refine ⟨?_, ?_⟩
  · intro I
    exact physicalInterfaceThirdStageVolume_lowerSortings I
  · refine ⟨⟨physicalInterface_commonStripVerticalEquiv n Θ₁ Θ₂⟩, ?_⟩
    refine ⟨⟨physicalInterface_commonStripDiagonalEquiv n Θ₁ Θ₂⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · intro I
      exact physicalInterfacePerturbedWeight_matchingInvariant U β hn φ ψ hφ hψ I
    · intro I k
      exact ⟨physicalInterfacePerturbedWeight_vertical U β hn φ hφ I k,
        by simpa [physicalInterfaceDiagonalAction] using
          physicalInterfacePerturbedWeight_cubeTranslate U β hn φ hφ I (k,k,k)⟩

end
end TiltedIsing.Impl.Transfer
