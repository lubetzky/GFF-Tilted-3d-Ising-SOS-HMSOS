-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.CutoffTV
public import TiltedIsing.Impl.Transfer.RootingVolumeAggregate

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Common volume strip for the physical HMSOS law

The common-strip count in the proof of Proposition 6.10 [`prop:history-rooting`],
§6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.Transfer

private abbrev HClass (n Θ₁ Θ₂ : ℕ+) := PhysicalHmsosHeightClass n Θ₁ Θ₂

private abbrev HStrip (n Θ₁ Θ₂ : ℕ+) (L : ℤ) :=
  {H : HClass n Θ₁ Θ₂ // 0 ≤ physicalHmsosVolume n H.1 ∧
    physicalHmsosVolume n H.1 < L}

/-- The unrooted physical heights whose volume lies in a common strip
(§6.2.3 [`sec:hmsos-rooting`]). -/
abbrev PhysicalHmsosVolumeStrip (n Θ₁ Θ₂ : ℕ+) (L : ℕ) :=
  {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
    0 ≤ physicalHmsosVolume n H.1 ∧
    physicalHmsosVolume n H.1 < (L : ℤ)}

/-- The excess-energy Boltzmann weight on the physical height class
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosHeightClassWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) : ℝ :=
  Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))

/-- The weight sum over all physical heights in a volume strip
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosVolumeStripPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (L : ℕ) : ℝ :=
  ∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L,
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1

/-- The sum over the disjoint union of complete physical preimages indexed by the
Γ-compatible tilings, i.e. `∑_M Z_{β,φ_M}` in the source
(§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def physicalHmsosDiagonalSectorPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  ∑' p : RootingVolumeExactPreimageSum n Θ₁ Θ₂,
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1

/-- The vertical volume increment `n²` from the proof of Proposition 6.10 [`prop:history-rooting`]
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosVerticalVolumePeriod (n : ℕ+) : ℕ := (n : ℕ) ^ 2

/-- The diagonal volume increment `N₀=n(n+Θ₁+Θ₂)` from
the proof of Proposition 6.10 [`prop:history-rooting`] (§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosDiagonalVolumePeriod (n Θ₁ Θ₂ : ℕ+) : ℕ :=
  (n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ))

/-- The source vertical translation action `τ_{e₃}` on the periodic height class. -/
def physicalHmsosVerticalAction (n Θ₁ Θ₂ : ℕ+) (k : ℤ)
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
  ⟨physicalHmsosTranslate (0, 0, k) H.1,
    physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 (0, 0, k)⟩

private abbrev verticalAction (n Θ₁ Θ₂ : ℕ+) (k : ℤ)
    (H : HClass n Θ₁ Θ₂) : HClass n Θ₁ Θ₂ :=
  physicalHmsosVerticalAction n Θ₁ Θ₂ k H

private def diagonalAction (n Θ₁ Θ₂ : ℕ+) (k : ℤ)
    (H : HClass n Θ₁ Θ₂) : HClass n Θ₁ Θ₂ :=
  ⟨physicalHmsosTranslate (k, k, k) H.1,
    physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 (k, k, k)⟩

private theorem heightTranslate_comp (v w : ℤ × ℤ × ℤ)
    (H : ℤ × ℤ → ℤ) :
    physicalHmsosTranslate v (physicalHmsosTranslate w H) =
      physicalHmsosTranslate (v + w) H := by
  funext x
  change H (x.1 - v.1 - w.1, x.2 - v.2.1 - w.2.1) + w.2.2 + v.2.2 =
    H (x.1 - (v + w).1, x.2 - (v + w).2.1) + (v + w).2.2
  have hx : x.1 - v.1 - w.1 = x.1 - (v + w).1 := by
    simp [Prod.fst_add]
    ring
  have hy : x.2 - v.2.1 - w.2.1 = x.2 - (v + w).2.1 := by
    simp [Prod.snd_add, Prod.fst_add]
    ring
  rw [hx, hy]
  simp [Prod.snd_add]
  ring

/-- Physical heights modulo the vertical translation `τ_{e₃}`
(§6.2.3 [`sec:hmsos-rooting`]). -/
def physicalHmsosVerticalSetoid (n Θ₁ Θ₂ : ℕ+) :
    Setoid (PhysicalHmsosHeightClass n Θ₁ Θ₂) where
  r H K := ∃ k : ℤ, K = physicalHmsosVerticalAction n Θ₁ Θ₂ k H
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro H
      exact ⟨0, by
        apply Subtype.ext
        funext x
        simp [physicalHmsosVerticalAction, physicalHmsosTranslate]⟩
    · intro H K h
      rcases h with ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      apply Subtype.ext
      change H.1 = physicalHmsosTranslate (0, 0, -k)
          (physicalHmsosTranslate (0, 0, k) H.1)
      funext x
      simp [physicalHmsosTranslate]
    · intro H K J hHK hKJ
      rcases hHK with ⟨k, rfl⟩
      rcases hKJ with ⟨l, rfl⟩
      refine ⟨l + k, ?_⟩
      apply Subtype.ext
      change physicalHmsosTranslate (0, 0, l)
          (physicalHmsosTranslate (0, 0, k) H.1) =
        physicalHmsosTranslate (0, 0, l + k) H.1
      rw [heightTranslate_comp]
      rfl

/-- Orbits of physical heights under the vertical translation `τ_{e₃}`. -/
abbrev PhysicalHmsosVerticalOrbit (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (physicalHmsosVerticalSetoid n Θ₁ Θ₂)

private def physicalVerticalRoot (n Θ₁ Θ₂ : ℕ+)
    (H : HClass n Θ₁ Θ₂) : PhysicalHmsosRoot n Θ₁ Θ₂ := by
  let K := verticalAction n Θ₁ Θ₂ (-H.1 (0, 0)) H
  refine ⟨K.1, K.2, ?_⟩
  change physicalHmsosTranslate (0, 0, -H.1 (0, 0)) H.1 (0, 0) = 0
  simp [physicalHmsosTranslate]

private theorem physicalVerticalRoot_eq_of_rel (n Θ₁ Θ₂ : ℕ+)
    {H K : HClass n Θ₁ Θ₂}
    (hHK : (physicalHmsosVerticalSetoid n Θ₁ Θ₂).r H K) :
    physicalVerticalRoot n Θ₁ Θ₂ H = physicalVerticalRoot n Θ₁ Θ₂ K := by
  rcases hHK with ⟨k, rfl⟩
  apply Subtype.ext
  funext x
  simp [physicalVerticalRoot, verticalAction, physicalHmsosVerticalAction,
    physicalHmsosTranslate]

private noncomputable def verticalOrbitToRoot (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ → PhysicalHmsosRoot n Θ₁ Θ₂ :=
  Quotient.lift (physicalVerticalRoot n Θ₁ Θ₂)
    (fun _ _ h => physicalVerticalRoot_eq_of_rel n Θ₁ Θ₂ h)

private def rootAsHeightClass (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : HClass n Θ₁ Θ₂ :=
  ⟨H.1, H.2.1⟩

private def rootToVerticalOrbit (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosRoot n Θ₁ Θ₂ → PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ :=
  fun H => Quotient.mk _ (rootAsHeightClass n Θ₁ Θ₂ H)

private theorem verticalRoot_roundtrip (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    verticalOrbitToRoot n Θ₁ Θ₂ (rootToVerticalOrbit n Θ₁ Θ₂ H) = H := by
  apply Subtype.ext
  funext x
  simp [verticalOrbitToRoot, rootToVerticalOrbit, physicalVerticalRoot,
    verticalAction, physicalHmsosVerticalAction, rootAsHeightClass,
    physicalHmsosTranslate, H.2.2]

private noncomputable def verticalOrbitRootEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ ≃ PhysicalHmsosRoot n Θ₁ Θ₂ where
  toFun := verticalOrbitToRoot n Θ₁ Θ₂
  invFun := rootToVerticalOrbit n Θ₁ Θ₂
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro H
    change Quotient.mk _ (rootAsHeightClass n Θ₁ Θ₂
      (physicalVerticalRoot n Θ₁ Θ₂ H)) = Quotient.mk _ H
    apply Quotient.sound
    refine ⟨H.1 (0, 0), ?_⟩
    apply Subtype.ext
    funext x
    simp [physicalVerticalRoot, verticalAction, physicalHmsosVerticalAction, rootAsHeightClass,
      physicalHmsosTranslate]
  right_inv := verticalRoot_roundtrip n Θ₁ Θ₂

private def verticalVolumeStep (n : ℕ+) : ℤ := ((n : ℕ) : ℤ) ^ 2

private theorem verticalVolumeStep_pos (n : ℕ+) : 0 < verticalVolumeStep n := by
  dsimp [verticalVolumeStep]
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  positivity

private theorem verticalAction_volume (n Θ₁ Θ₂ : ℕ+)
    (k : ℤ) (H : HClass n Θ₁ Θ₂) :
    physicalHmsosVolume n (verticalAction n Θ₁ Θ₂ k H).1 =
      physicalHmsosVolume n H.1 + verticalVolumeStep n * k := by
  have h := physicalHmsosVolume_translate n Θ₁ Θ₂ H.1 H.2 (0, 0, k)
  change physicalHmsosVolume n (physicalHmsosTranslate (0, 0, k) H.1) -
      physicalHmsosVolume n H.1 = _ at h
  dsimp [verticalVolumeStep]
  have hv : ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * 0 +
      ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * 0 +
      ((n : ℕ) : ℤ) ^ 2 * k = ((n : ℕ) : ℤ) ^ 2 * k := by ring
  rw [hv] at h
  change physicalHmsosVolume n (physicalHmsosTranslate (0, 0, k) H.1) =
      physicalHmsosVolume n H.1 + ((n : ℕ) : ℤ) ^ 2 * k
  linarith

private theorem diagonalAction_volume (n Θ₁ Θ₂ : ℕ+)
    (k : ℤ) (H : HClass n Θ₁ Θ₂) :
    physicalHmsosVolume n (diagonalAction n Θ₁ Θ₂ k H).1 =
      physicalHmsosVolume n H.1 +
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * k := by
  have hphys : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
    simpa only [physicalHmsosRootingClass_eq_periods] using H.2
  have h := physicalHmsosVolume_diagonalTranslate n Θ₁ Θ₂ H.1 hphys k
  change physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) = _ at h
  simpa [diagonalAction] using h

private theorem physicalVerticalRoot_volume_window (n Θ₁ Θ₂ : ℕ+)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) :
    0 ≤ physicalHmsosVolume n (physicalHmsosTranslate
      (0, 0, -(physicalHmsosVolume n H.1 / verticalVolumeStep n)) H.1) ∧
    physicalHmsosVolume n (physicalHmsosTranslate
      (0, 0, -(physicalHmsosVolume n H.1 / verticalVolumeStep n)) H.1) <
        verticalVolumeStep n := by
  let V := physicalHmsosVolume n H.1
  let S := verticalVolumeStep n
  have hS : 0 < S := verticalVolumeStep_pos n
  have hrem : 0 ≤ V % S ∧ V % S < S :=
    ⟨Int.emod_nonneg _ hS.ne', Int.emod_lt_of_pos _ hS⟩
  have hvol : physicalHmsosVolume n (physicalHmsosTranslate
      (0, 0, -(V / S)) H.1) = V % S := by
    have hv := physicalHmsosVolume_translate n Θ₁ Θ₂ H.1
      (by exact H.2.1) (0, 0, -(V / S))
    have hv' : physicalHmsosVolume n (physicalHmsosTranslate
        (0, 0, -(V / S)) H.1) = V + S * (-(V / S)) := by
      dsimp [S, verticalVolumeStep] at hv ⊢
      have hzero : ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * 0 +
          ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * 0 = 0 := by ring
      rw [hzero] at hv
      linarith
    rw [hv']
    have hdiv : V % S + S * (V / S) = V := Int.emod_add_mul_ediv V S
    calc
      V + S * (-(V / S)) = V - S * (V / S) := by ring
      _ = V % S := by linarith
  rw [hvol]
  exact hrem

private noncomputable def verticalWindowRepresentative (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ → HClass n Θ₁ Θ₂ := fun q => by
  let R := verticalOrbitRootEquiv n Θ₁ Θ₂ q
  let K := rootAsHeightClass n Θ₁ Θ₂ R
  let k := -(physicalHmsosVolume n K.1 / verticalVolumeStep n)
  exact verticalAction n Θ₁ Θ₂ k K

private theorem verticalWindowRepresentative_class (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂) :
    Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
      (verticalWindowRepresentative n Θ₁ Θ₂ q) = q := by
  have hroot : rootToVerticalOrbit n Θ₁ Θ₂
      (verticalOrbitRootEquiv n Θ₁ Θ₂ q) = q :=
    (verticalOrbitRootEquiv n Θ₁ Θ₂).left_inv q
  have hshift : verticalWindowRepresentative n Θ₁ Θ₂ q =
      verticalAction n Θ₁ Θ₂
        (-(physicalHmsosVolume n
          (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q)).1 /
            verticalVolumeStep n))
        (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q)) := rfl
  rw [hshift]
  have hrel : (physicalHmsosVerticalSetoid n Θ₁ Θ₂).r
      (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q))
      (verticalWindowRepresentative n Θ₁ Θ₂ q) := by
    exact ⟨_, rfl⟩
  have hsymm : (physicalHmsosVerticalSetoid n Θ₁ Θ₂).r
      (verticalWindowRepresentative n Θ₁ Θ₂ q)
      (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q)) :=
    (physicalHmsosVerticalSetoid n Θ₁ Θ₂).iseqv.symm hrel
  have hroot' : Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
      (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q)) = q := by
    change Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
      (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q)) = q at hroot
    exact hroot
  have hfirst : Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
      (verticalWindowRepresentative n Θ₁ Θ₂ q) =
        Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
          (rootAsHeightClass n Θ₁ Θ₂ (verticalOrbitRootEquiv n Θ₁ Θ₂ q)) :=
    Quotient.sound hsymm
  exact hfirst.trans hroot'

private theorem verticalWindowRepresentative_window (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂) :
    0 ≤ physicalHmsosVolume n (verticalWindowRepresentative n Θ₁ Θ₂ q).1 ∧
      physicalHmsosVolume n (verticalWindowRepresentative n Θ₁ Θ₂ q).1 <
        verticalVolumeStep n := by
  dsimp [verticalWindowRepresentative, verticalAction, physicalHmsosVerticalAction]
  exact physicalVerticalRoot_volume_window n Θ₁ Θ₂
    (verticalOrbitRootEquiv n Θ₁ Θ₂ q)

private theorem verticalAction_comp (n Θ₁ Θ₂ : ℕ+)
    (k l : ℤ) (H : HClass n Θ₁ Θ₂) :
    verticalAction n Θ₁ Θ₂ k (verticalAction n Θ₁ Θ₂ l H) =
      verticalAction n Θ₁ Θ₂ (k + l) H := by
  apply Subtype.ext
  change physicalHmsosTranslate (0, 0, k)
      (physicalHmsosTranslate (0, 0, l) H.1) = _
  rw [heightTranslate_comp]
  rfl

private theorem diagonalAction_comp (n Θ₁ Θ₂ : ℕ+)
    (k l : ℤ) (H : HClass n Θ₁ Θ₂) :
    diagonalAction n Θ₁ Θ₂ k (diagonalAction n Θ₁ Θ₂ l H) =
      diagonalAction n Θ₁ Θ₂ (k + l) H := by
  apply Subtype.ext
  change physicalHmsosTranslate (k, k, k)
      (physicalHmsosTranslate (l, l, l) H.1) = _
  rw [heightTranslate_comp]
  rfl

private theorem diagonalAction_id (n Θ₁ Θ₂ : ℕ+) (H : HClass n Θ₁ Θ₂) :
    diagonalAction n Θ₁ Θ₂ 0 H = H := by
  apply Subtype.ext
  funext x
  simp [diagonalAction, physicalHmsosTranslate]

private theorem verticalAction_id (n Θ₁ Θ₂ : ℕ+) (H : HClass n Θ₁ Θ₂) :
    verticalAction n Θ₁ Θ₂ 0 H = H := by
  apply Subtype.ext
  funext x
  simp [verticalAction, physicalHmsosVerticalAction, physicalHmsosTranslate]

private theorem diagonalOrbitSetoid_eq_action (n Θ₁ Θ₂ : ℕ+)
    (H K : HClass n Θ₁ Θ₂) :
    (physicalHmsosDiagonalSetoid n Θ₁ Θ₂).r H K ↔
      ∃ k : ℤ, K = diagonalAction n Θ₁ Θ₂ k H := by
  change (∃ k : ℤ,
      K.1 = physicalHmsosTranslate (k, k, k) H.1) ↔
    ∃ k : ℤ, K = diagonalAction n Θ₁ Θ₂ k H
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val hk⟩

private theorem diagonalWindowRepresentative_class (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
      (rootingVolumeOrbitToPreimage n Θ₁ Θ₂ q).1 = q := by
  change rootingVolumePreimageToOrbit n Θ₁ Θ₂
      (rootingVolumeOrbitToPreimage n Θ₁ Θ₂ q) = q
  exact (rootingVolumeUniqueLiftEquiv n Θ₁ Θ₂).left_inv q

private theorem diagonalWindowRepresentative_window (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    0 ≤ physicalHmsosVolume n (rootingVolumeOrbitToPreimage n Θ₁ Θ₂ q).1.1 ∧
      physicalHmsosVolume n (rootingVolumeOrbitToPreimage n Θ₁ Θ₂ q).1.1 <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) :=
  (rootingVolumeOrbitToPreimage n Θ₁ Θ₂ q).2

private theorem verticalWeight_invariant (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (k : ℤ) (H : HClass n Θ₁ Θ₂) :
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂
        (verticalAction n Θ₁ Θ₂ k H) =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H := by
  simp only [physicalHmsosHeightClassWeight, verticalAction, physicalHmsosVerticalAction]
  rw [physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2 (0, 0, k)]

private theorem diagonalWeight_invariant (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (k : ℤ) (H : HClass n Θ₁ Θ₂) :
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂
        (diagonalAction n Θ₁ Θ₂ k H) =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H := by
  simp only [physicalHmsosHeightClassWeight, diagonalAction]
  rw [physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ H.1 H.2 (k, k, k)]

private theorem physicalWeight_nonneg (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (H : HClass n Θ₁ Θ₂) :
    0 ≤ physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H := by
  exact (Real.exp_pos _).le

private theorem verticalWindowRepresentative_weight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂) :
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂
        (verticalWindowRepresentative n Θ₁ Θ₂ q) =
      physicalHmsosAtomWeight β n Θ₁ Θ₂
        (verticalOrbitRootEquiv n Θ₁ Θ₂ q) := by
  let hroot := verticalOrbitRootEquiv n Θ₁ Θ₂ q
  have hE : physicalHmsosExcessEnergy n Θ₁ Θ₂
      (verticalWindowRepresentative n Θ₁ Θ₂ q).1 =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ hroot.1 := by
    dsimp [verticalWindowRepresentative, verticalAction, physicalHmsosVerticalAction,
      rootAsHeightClass]
    simpa [hroot] using physicalHmsosExcessEnergy_translate n Θ₁ Θ₂ hroot.1 hroot.2.1
      (0, 0, -(physicalHmsosVolume n hroot.1 / verticalVolumeStep n))
  simpa only [physicalHmsosHeightClassWeight, physicalHmsosAtomWeight, hroot] using
    congrArg (fun e : ℤ => Real.exp (-β * (e : ℝ))) hE

private theorem orbitStripShift_exists
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (m : ℕ) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (hzero : ∀ x, act 0 x = x)
    (hcomp : ∀ k l x, act k (act l x) = act (k + l) x)
    (hrel : ∀ x y, s.r x y ↔ ∃ k : ℤ, y = act k x)
    (rep : Quotient s → α)
    (hrep : ∀ q, Quotient.mk s (rep q) = q)
    (hrepWindow : ∀ q, 0 ≤ V (rep q) ∧ V (rep q) < step)
    (x : α) (hx : 0 ≤ V x ∧ V x < step * (m : ℤ)) :
    ∃ k : ℤ, x = act k (rep (Quotient.mk s x)) ∧ 0 ≤ k ∧ k < (m : ℤ) := by
  let q := Quotient.mk s x
  have hquot : Quotient.mk s x = Quotient.mk s (rep q) := by
    rw [hrep]
  have hrel' : s.r x (rep q) := Quotient.exact hquot
  obtain ⟨l, hl⟩ := (hrel x (rep q)).mp hrel'
  have hshift : x = act (-l) (rep q) := by
    calc
      x = act 0 x := (hzero x).symm
      _ = act ((-l) + l) x := by congr 1 <;> omega
      _ = act (-l) (act l x) := (hcomp (-l) l x).symm
      _ = act (-l) (rep q) := by rw [← hl]
  have hvol : V x = V (rep q) + step * (-l) := by
    rw [hshift, hact]
  have hnonneg : 0 ≤ -l := by
    by_contra hneg
    have hk : -l ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hk hstep.le
    have hwindow := hrepWindow q
    nlinarith
  have hupper : -l < (m : ℤ) := by
    by_contra hge
    have hk : (m : ℤ) ≤ -l := by omega
    have hmul := mul_le_mul_of_nonneg_left hk hstep.le
    have hwindow := hrepWindow q
    nlinarith
  exact ⟨-l, hshift, hnonneg, hupper⟩

private theorem orbitStripShift_unique
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (rep : Quotient s → α) (q : Quotient s) (x : α)
    {k l : ℤ} (hk : x = act k (rep q)) (hl : x = act l (rep q)) : k = l := by
  have hkv := hact k (rep q)
  have hlv := hact l (rep q)
  rw [← hk] at hkv
  rw [← hl] at hlv
  nlinarith [hstep]

private noncomputable def orbitStripEquiv
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (m : ℕ) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (hzero : ∀ x, act 0 x = x)
    (hcomp : ∀ k l x, act k (act l x) = act (k + l) x)
    (hrel : ∀ x y, s.r x y ↔ ∃ k : ℤ, y = act k x)
    (rep : Quotient s → α)
    (hrep : ∀ q, Quotient.mk s (rep q) = q)
    (hrepWindow : ∀ q, 0 ≤ V (rep q) ∧ V (rep q) < step) :
    {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)} ≃ Quotient s × Fin m := by
  classical
  let shift (x : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)}) : ℤ :=
    Classical.choose (orbitStripShift_exists s act V step m hstep hact hzero hcomp hrel
      rep hrep hrepWindow x.1 x.2)
  have shift_spec (x : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)}) :
      x.1 = act (shift x) (rep (Quotient.mk s x.1)) ∧
        0 ≤ shift x ∧ shift x < (m : ℤ) :=
    Classical.choose_spec (orbitStripShift_exists s act V step m hstep hact hzero hcomp hrel
      rep hrep hrepWindow x.1 x.2)
  refine
    { toFun := fun x =>
        (Quotient.mk s x.1,
          ⟨(shift x).toNat, by
            have h := (shift_spec x).2.2
            have hn := (shift_spec x).2.1
            omega⟩)
      invFun := fun qk =>
        ⟨act (qk.2.val : ℤ) (rep qk.1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hw := hrepWindow qk.1
    rw [hact]
    constructor
    · have hstep0 : 0 ≤ step * (qk.2.val : ℤ) :=
        mul_nonneg hstep.le (by exact_mod_cast Nat.zero_le qk.2.val)
      linarith
    · have hlt : (qk.2.val : ℤ) < (m : ℤ) := by exact_mod_cast qk.2.isLt
      have hii : (qk.2.val : ℤ) + 1 ≤ (m : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_left hii hstep.le
      linarith
  · intro x
    apply Subtype.ext
    have h := shift_spec x
    have hcast : ((shift x).toNat : ℤ) = shift x := Int.toNat_of_nonneg h.2.1
    change act ((shift x).toNat : ℤ)
        (rep (Quotient.mk s x.1)) = x.1
    rw [hcast]
    exact h.1.symm
  · intro qk
    let i : ℤ := qk.2.val
    have hback : s.r (act i (rep qk.1)) (rep qk.1) := by
      apply (hrel _ _).2
      refine ⟨-i, ?_⟩
      calc
        rep qk.1 = act 0 (rep qk.1) := (hzero _).symm
        _ = act (-i + i) (rep qk.1) := by congr 1 <;> ring
        _ = act (-i) (act i (rep qk.1)) := (hcomp _ _ _).symm
    have hquot : Quotient.mk s (act i (rep qk.1)) = qk.1 := by
      calc
        Quotient.mk s (act i (rep qk.1)) = Quotient.mk s (rep qk.1) :=
          Quotient.sound hback
        _ = qk.1 := hrep qk.1
    let z : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)} :=
      ⟨act i (rep qk.1), by
        rw [hact]
        have hw := hrepWindow qk.1
        have hi : 0 ≤ i ∧ i + 1 ≤ (m : ℤ) := by
          dsimp [i]
          constructor
          · exact_mod_cast Nat.zero_le qk.2.val
          · exact_mod_cast Nat.succ_le_of_lt qk.2.isLt
        have hmul0 := mul_nonneg hstep.le hi.1
        have hmul1 := mul_le_mul_of_nonneg_left hi.2 hstep.le
        constructor <;> nlinarith⟩
    have hspec := shift_spec z
    have hrepq : rep (Quotient.mk s z.1) = rep qk.1 := congrArg rep hquot
    have hshiftEq := orbitStripShift_unique s act V step hstep hact rep qk.1 z.1
      (by simpa [hrepq] using hspec.1) (by rfl)
    apply Prod.ext
    · exact hquot
    · apply Fin.ext
      have hnat := congrArg Int.toNat hshiftEq
      simpa [i] using hnat

private noncomputable def orbitStripFiberEquiv
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (m : ℕ) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (hzero : ∀ x, act 0 x = x)
    (hcomp : ∀ k l x, act k (act l x) = act (k + l) x)
    (hrel : ∀ x y, s.r x y ↔ ∃ k : ℤ, y = act k x)
    (rep : Quotient s → α)
    (hrep : ∀ q, Quotient.mk s (rep q) = q)
    (hrepWindow : ∀ q, 0 ≤ V (rep q) ∧ V (rep q) < step)
    (q : Quotient s) :
    {x : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)} //
      Quotient.mk s x.1 = q} ≃ Fin m := by
  classical
  let e := orbitStripEquiv s act V step m hstep hact hzero hcomp hrel rep hrep hrepWindow
  refine
    { toFun := fun x => (e x.1).2
      invFun := fun i => ⟨e.symm (q, i), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := congrArg Prod.fst (e.right_inv (q, i))
    exact h
  · intro x
    apply Subtype.ext
    calc
      e.symm (q, (e x.1).2) = e.symm (e x.1) := by
        congr 1
        apply Prod.ext
        · exact x.2.symm
        · rfl
      _ = x.1 := e.left_inv x.1
  · intro i
    exact congrArg Prod.snd (e.right_inv (q, i))

private noncomputable def subtypeEquivOfIff
    {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    {x : α // P x} ≃ {x : α // Q x} where
  toFun x := ⟨x.1, (h x.1).mp x.2⟩
  invFun x := ⟨x.1, (h x.1).mpr x.2⟩
  left_inv := by intro x; apply Subtype.ext; rfl
  right_inv := by intro x; apply Subtype.ext; rfl

private noncomputable def physicalHmsosStripCarrierEquiv
    (n Θ₁ Θ₂ : ℕ+) (L : ℕ) {P : HClass n Θ₁ Θ₂ → Prop}
    (hP : ∀ H, P H ↔
      0 ≤ physicalHmsosVolume n H.1 ∧ physicalHmsosVolume n H.1 < (L : ℤ)) :
    {H : HClass n Θ₁ Θ₂ // P H} ≃ PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L := by
  exact subtypeEquivOfIff (by
    intro H
    simpa [PhysicalHmsosVolumeStrip, HClass] using hP H)

private noncomputable def orbitStripFiberTransport
    {α : Type*} (s : Setoid α) {P Q : α → Prop}
    (e : {x : α // P x} ≃ {x : α // Q x})
    (hval : ∀ x, (e x).1 = x.1) (q : Quotient s) :
    {x : {x : α // P x} // Quotient.mk s x.1 = q} ≃
      {x : {x : α // Q x} // Quotient.mk s x.1 = q} where
  toFun x := ⟨e x.1, by
    rw [hval x.1]
    exact x.2⟩
  invFun x := ⟨e.symm x.1, by
    have hsymm : (e.symm x.1).1 = x.1.1 := by
      exact (hval (e.symm x.1)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply x.1))
    rw [hsymm]
    exact x.2⟩
  left_inv := by intro x; apply Subtype.ext; exact e.left_inv x.1
  right_inv := by intro x; apply Subtype.ext; exact e.right_inv x.1

private theorem orbitStripSummable
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (m : ℕ) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (hzero : ∀ x, act 0 x = x)
    (hcomp : ∀ k l x, act k (act l x) = act (k + l) x)
    (hrel : ∀ x y, s.r x y ↔ ∃ k : ℤ, y = act k x)
    (rep : Quotient s → α)
    (hrep : ∀ q, Quotient.mk s (rep q) = q)
    (hrepWindow : ∀ q, 0 ≤ V (rep q) ∧ V (rep q) < step)
    (w : α → ℝ) (hw : ∀ k x, w (act k x) = w x)
    (hpos : ∀ x, 0 ≤ w x)
    (hbase : Summable (fun q : Quotient s => w (rep q))) :
    Summable (fun x : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)} => w x.1) := by
  classical
  let e := orbitStripEquiv s act V step m hstep hact hzero hcomp hrel rep hrep hrepWindow
  have hfiniteFiber (q : Quotient s) :
      Summable (fun i : Fin m => w (rep q)) :=
    (hasSum_fintype (fun i : Fin m => w (rep q))).summable
  have hfiber (q : Quotient s) :
      (∑' i : Fin m, w (rep q)) = (m : ℝ) * w (rep q) := by
    rw [tsum_fintype]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsumFiber : Summable (fun q : Quotient s => ∑' i : Fin m, w (rep q)) := by
    have hscaled : Summable (fun q : Quotient s => (m : ℝ) * w (rep q)) :=
      hbase.mul_left _
    exact hscaled.congr (fun q => (hfiber q).symm)
  have hprod : Summable (fun p : Quotient s × Fin m => w (rep p.1)) :=
    (summable_prod_of_nonneg (f := fun p : Quotient s × Fin m => w (rep p.1))
      (by intro p; exact hpos (rep p.1))).2 ⟨hfiniteFiber, hsumFiber⟩
  have hcomp := hprod.comp_injective e.injective
  refine hcomp.congr ?_
  intro x
  have hInv : (e.symm (e x)).1 = act ((e x).2.val : ℤ) (rep (e x).1) := rfl
  calc
    w (rep (e x).1) = w ((e.symm (e x)).1) := by
      rw [hInv]
      exact (hw _ _).symm
    _ = w x.1 := congrArg (fun y : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)} => w y.1)
      (e.left_inv x)

private theorem orbitStrip_tsum_eq
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (m : ℕ) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (hzero : ∀ x, act 0 x = x)
    (hcomp : ∀ k l x, act k (act l x) = act (k + l) x)
    (hrel : ∀ x y, s.r x y ↔ ∃ k : ℤ, y = act k x)
    (rep : Quotient s → α)
    (hrep : ∀ q, Quotient.mk s (rep q) = q)
    (hrepWindow : ∀ q, 0 ≤ V (rep q) ∧ V (rep q) < step)
    (w : α → ℝ) (hw : ∀ k x, w (act k x) = w x)
    (hpos : ∀ x, 0 ≤ w x)
    (hbase : Summable (fun q : Quotient s => w (rep q))) :
    (∑' x : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)}, w x.1) =
      (m : ℝ) * ∑' q : Quotient s, w (rep q) := by
  classical
  let e := orbitStripEquiv s act V step m hstep hact hzero hcomp hrel rep hrep hrepWindow
  have hprod : Summable (fun p : Quotient s × Fin m => w (rep p.1)) := by
    apply (summable_prod_of_nonneg (f := fun p : Quotient s × Fin m => w (rep p.1))
      (by intro p; exact hpos (rep p.1))).2
    constructor
    · intro q
      exact (hasSum_fintype (fun i : Fin m => w (rep q))).summable
    · have hscale : Summable (fun q : Quotient s => (m : ℝ) * w (rep q)) :=
        hbase.mul_left _
      refine hscale.congr ?_
      intro q
      rw [tsum_fintype]
      simp [Finset.sum_const, nsmul_eq_mul]
  have hfiber (q : Quotient s) : Summable (fun i : Fin m => w (rep q)) :=
    (hasSum_fintype (fun i : Fin m => w (rep q))).summable
  have hprodTsum := hprod.tsum_prod' hfiber
  calc
    (∑' x : {x : α // 0 ≤ V x ∧ V x < step * (m : ℤ)}, w x.1) =
        ∑' p : Quotient s × Fin m, w ((e.symm p).1) :=
      (e.symm.tsum_eq (fun x => w x.1)).symm
    _ = ∑' p : Quotient s × Fin m, w (rep p.1) := by
      apply tsum_congr
      intro p
      have hInv : (e.symm p).1 = act (p.2.val : ℤ) (rep p.1) := rfl
      rw [hInv]
      exact hw _ _
    _ = ∑' q : Quotient s, ∑' i : Fin m, w (rep q) := hprodTsum
    _ = ∑' q : Quotient s, (m : ℝ) * w (rep q) := by
      apply tsum_congr
      intro q
      rw [tsum_fintype]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℝ) * ∑' q : Quotient s, w (rep q) := tsum_mul_left

private theorem orbitBaseSummable_of_strip
    {α : Type*} (s : Setoid α) (act : ℤ → α → α) (V : α → ℤ)
    (step : ℤ) (m : ℕ) (hm : 0 < m) (hstep : 0 < step)
    (hact : ∀ k x, V (act k x) = V x + step * k)
    (hzero : ∀ x, act 0 x = x)
    (hcomp : ∀ k l x, act k (act l x) = act (k + l) x)
    (hrel : ∀ x y, s.r x y ↔ ∃ k : ℤ, y = act k x)
    (rep : Quotient s → α)
    (hrep : ∀ q, Quotient.mk s (rep q) = q)
    (hrepWindow : ∀ q, 0 ≤ V (rep q) ∧ V (rep q) < step)
    (w : α → ℝ) (hstrip : Summable (fun x : {x : α //
      0 ≤ V x ∧ V x < step * (m : ℤ)} => w x.1)) :
    Summable (fun q : Quotient s => w (rep q)) := by
  classical
  let e := orbitStripEquiv s act V step m hstep hact hzero hcomp hrel rep hrep hrepWindow
  let i0 : Fin m := ⟨0, hm⟩
  have hinj : Function.Injective (fun q : Quotient s => e.symm (q, i0)) := by
    intro q r h
    have h' := e.symm.injective h
    exact congrArg Prod.fst h'
  have hcomp := hstrip.comp_injective
    (i := fun q : Quotient s => e.symm (q, i0)) hinj
  refine hcomp.congr ?_
  intro q
  change w ((e.symm (q, i0)).1) = w (rep q)
  have hval : (e.symm (q, i0)).1 = act (i0.val : ℤ) (rep q) := rfl
  rw [hval]
  have hi0 : (i0.val : ℤ) = 0 := by rfl
  rw [hi0, hzero]

private theorem nat_div_quotient_mul {d L : ℕ} (hd : d ∣ L) :
    d * (L / d) = L := by
  exact Nat.mul_div_cancel' hd

private theorem nat_div_positive {d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hdiv : d ∣ L) : 0 < L / d := by
  have hmul := nat_div_quotient_mul hdiv
  by_contra hnot
  have hz : L / d = 0 := Nat.eq_zero_of_not_pos hnot
  rw [hz] at hmul
  omega

private theorem int_period_mul_quotient {d L : ℕ} (hdiv : d ∣ L) :
    (d : ℤ) * ((L / d : ℕ) : ℤ) = (L : ℤ) := by
  exact_mod_cast nat_div_quotient_mul hdiv

/-- The common-strip orbit count and physical partition ratio
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsos_strip_counting (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂) ∧
    Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1) ∧
    (∀ L : ℕ, 0 < L →
      physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ ∣ L →
      physicalHmsosVerticalVolumePeriod n ∣ L →
      (∀ q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂,
        Nonempty ({H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
          Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H.1 = q} ≃
            Fin (L / physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂))) ∧
      (∀ q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂,
        Nonempty ({H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
          Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂) H.1 = q} ≃
            Fin (L / physicalHmsosVerticalVolumePeriod n))) ∧
      physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
          ((L / physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℕ) : ℝ) *
            physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ ∧
      physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
          ((L / physicalHmsosVerticalVolumePeriod n : ℕ) : ℝ) *
            physicalHmsosAtomPartition β n Θ₁ Θ₂) ∧
    physicalHmsosAtomPartition β n Θ₁ Θ₂ =
      ((physicalHmsosVerticalVolumePeriod n : ℝ) /
        (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ)) *
          physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
  classical
  let N₀ := physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂
  let nSq := physicalHmsosVerticalVolumePeriod n
  let V : HClass n Θ₁ Θ₂ → ℤ := fun H => physicalHmsosVolume n H.1
  let w : HClass n Θ₁ Θ₂ → ℝ := physicalHmsosHeightClassWeight β n Θ₁ Θ₂
  let vrep := verticalWindowRepresentative n Θ₁ Θ₂
  let drep := fun q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ =>
    (rootingVolumeOrbitToPreimage n Θ₁ Θ₂ q).1
  let ve := verticalOrbitRootEquiv n Θ₁ Θ₂
  let de := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
  have hN₀ : 0 < N₀ := by
    dsimp [N₀, physicalHmsosDiagonalVolumePeriod]
    positivity
  have hnSq : 0 < nSq := by
    dsimp [nSq, physicalHmsosVerticalVolumePeriod]
    positivity
  have hroot : Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂) :=
    (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2
  have hbaseV₀ : Summable (fun q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ =>
      physicalHmsosAtomWeight β n Θ₁ Θ₂ (ve q)) :=
    hroot.comp_injective (i := ve) ve.injective
  have hbaseV : Summable (fun q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ => w (vrep q)) := by
    refine hbaseV₀.congr ?_
    intro q
    exact (verticalWindowRepresentative_weight β n Θ₁ Θ₂ q).symm
  have hbaseV_tsum :
      (∑' q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂, w (vrep q)) =
        physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
    calc
      (∑' q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂, w (vrep q)) =
          ∑' q, physicalHmsosAtomWeight β n Θ₁ Θ₂ (ve q) := by
            apply tsum_congr
            intro q
            exact verticalWindowRepresentative_weight β n Θ₁ Θ₂ q
      _ = ∑' H : PhysicalHmsosRoot n Θ₁ Θ₂,
            physicalHmsosAtomWeight β n Θ₁ Θ₂ H := ve.tsum_eq _
      _ = physicalHmsosAtomPartition β n Θ₁ Θ₂ := rfl
  have hdeField (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
      (de q).2.1 = drep q := by
    rfl
  have hDBaseSummable : ∀ L : ℕ, 0 < L → N₀ ∣ L → nSq ∣ L →
      Summable (fun q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => w (drep q)) := by
    intro L hL hDvd hVvd
    let m := L / N₀
    have hm : 0 < m := nat_div_positive hN₀ hL hDvd
    have hprod :
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) *
            (m : ℤ) = (L : ℤ) := by
      dsimp [m, N₀, physicalHmsosDiagonalVolumePeriod]
      exact_mod_cast nat_div_quotient_mul hDvd
    have hVstep : verticalVolumeStep n = (nSq : ℤ) := by
      dsimp [nSq, physicalHmsosVerticalVolumePeriod, verticalVolumeStep]
    have hVprod : verticalVolumeStep n * ((L / nSq : ℕ) : ℤ) = (L : ℤ) := by
      rw [hVstep]
      exact int_period_mul_quotient hVvd
    have hstrip : Summable (fun H : {H : HClass n Θ₁ Θ₂ //
        0 ≤ V H ∧ V H <
          (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) *
            (m : ℤ)} => w H.1) := by
      have h := orbitStripSummable
        (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
        (verticalAction n Θ₁ Θ₂) V (verticalVolumeStep n) (L / nSq)
        (verticalVolumeStep_pos n) (verticalAction_volume n Θ₁ Θ₂)
        (verticalAction_id n Θ₁ Θ₂) (verticalAction_comp n Θ₁ Θ₂)
        (by intro H K; rfl) vrep
        (verticalWindowRepresentative_class n Θ₁ Θ₂)
        (verticalWindowRepresentative_window n Θ₁ Θ₂) w
        (verticalWeight_invariant β n Θ₁ Θ₂)
        (physicalWeight_nonneg β n Θ₁ Θ₂) hbaseV
      let eV := physicalHmsosStripCarrierEquiv n Θ₁ Θ₂ L
        (P := fun H : HClass n Θ₁ Θ₂ =>
          0 ≤ V H ∧ V H < verticalVolumeStep n * ((L / nSq : ℕ) : ℤ))
        (by
          intro H
          constructor
          · rintro ⟨h0, hlt⟩
            exact ⟨h0, by rw [hVprod] at hlt; simpa [V] using hlt⟩
          · rintro ⟨h0, hlt⟩
            exact ⟨h0, by rw [← hVprod] at hlt; simpa [V] using hlt⟩)
      have hstripL : Summable (fun H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L =>
          w H.1) := by
        have htransport := h.comp_injective (i := eV.symm) eV.symm.injective
        exact htransport.congr (by intro H; rfl)
      let eD := physicalHmsosStripCarrierEquiv n Θ₁ Θ₂ L
        (P := fun H : HClass n Θ₁ Θ₂ =>
          0 ≤ V H ∧ V H <
            (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * (m : ℤ))
        (by
          intro H
          constructor
          · rintro ⟨h0, hlt⟩
            rw [hprod] at hlt
            exact ⟨h0, by simpa [V] using hlt⟩
          · rintro ⟨h0, hlt⟩
            rw [← hprod] at hlt
            exact ⟨h0, by simpa [V] using hlt⟩)
      have hgeneric := hstripL.comp_injective (i := eD) eD.injective
      exact hgeneric.congr (by intro H; rfl)
    exact orbitBaseSummable_of_strip
      (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
      (diagonalAction n Θ₁ Θ₂) V
      (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)
      m hm (by exact_mod_cast hN₀)
      (diagonalAction_volume n Θ₁ Θ₂)
      (diagonalAction_id n Θ₁ Θ₂)
      (diagonalAction_comp n Θ₁ Θ₂)
      (diagonalOrbitSetoid_eq_action n Θ₁ Θ₂)
      drep (diagonalWindowRepresentative_class n Θ₁ Θ₂)
      (diagonalWindowRepresentative_window n Θ₁ Θ₂)
      w hstrip
  have hL₀ : 0 < N₀ * nSq := Nat.mul_pos hN₀ hnSq
  have hDvd₀ : N₀ ∣ N₀ * nSq := ⟨nSq, rfl⟩
  have hVdvd₀ : nSq ∣ N₀ * nSq := ⟨N₀, by rw [Nat.mul_comm]⟩
  have hbaseD := hDBaseSummable (N₀ * nSq) hL₀ hDvd₀ hVdvd₀
  have hsector₀ : Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
      w p.2.1) := by
    have hcomp : Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
        w (drep (de.symm p))) :=
      hbaseD.comp_injective (i := de.symm) de.symm.injective
    refine hcomp.congr ?_
    intro p
    have hp : drep (de.symm p) = p.2.1 := by
      calc
        drep (de.symm p) = (de (de.symm p)).2.1 := (hdeField _).symm
        _ = p.2.1 := congrArg (fun z : RootingVolumeExactPreimageSum n Θ₁ Θ₂ => z.2.1)
          (de.apply_symm_apply p)
    exact congrArg w hp
  have hbaseD_tsum :
      (∑' q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂, w (drep q)) =
        physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
    calc
      (∑' q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂, w (drep q)) =
          ∑' q, w ((de q).2.1) := by
            apply tsum_congr
            intro q
            exact congrArg w (hdeField q).symm
      _ = ∑' p : RootingVolumeExactPreimageSum n Θ₁ Θ₂, w p.2.1 :=
        de.tsum_eq (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ => w p.2.1)
      _ = physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := rfl
  have hCommonStrip :
      ∀ L : ℕ, 0 < L → N₀ ∣ L → nSq ∣ L →
        (∀ q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂,
          Nonempty ({H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
            Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H.1 = q} ≃ Fin (L / N₀))) ∧
        (∀ q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂,
          Nonempty ({H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
            Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂) H.1 = q} ≃ Fin (L / nSq))) ∧
        physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
            ((L / N₀ : ℕ) : ℝ) * physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ ∧
        physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
            ((L / nSq : ℕ) : ℝ) * physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
    intro L hL hDvd hVvd
    let mD := L / N₀
    let mV := L / nSq
    have hmD : 0 < mD := nat_div_positive hN₀ hL hDvd
    have hmV : 0 < mV := nat_div_positive hnSq hL hVvd
    have hDprod :
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) *
            (mD : ℤ) = (L : ℤ) := by
      dsimp [mD, N₀, physicalHmsosDiagonalVolumePeriod]
      exact_mod_cast nat_div_quotient_mul hDvd
    have hVstep : verticalVolumeStep n = (nSq : ℤ) := by
      dsimp [nSq, physicalHmsosVerticalVolumePeriod, verticalVolumeStep]
    have hVprod : verticalVolumeStep n * (mV : ℤ) = (L : ℤ) := by
      rw [hVstep]
      exact int_period_mul_quotient hVvd
    let eDstrip := physicalHmsosStripCarrierEquiv n Θ₁ Θ₂ L
      (P := fun H : HClass n Θ₁ Θ₂ =>
        0 ≤ V H ∧ V H <
          (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * (mD : ℤ))
      (by
        intro H
        constructor
        · rintro ⟨h0, hlt⟩
          rw [hDprod] at hlt
          exact ⟨h0, by simpa [V] using hlt⟩
        · rintro ⟨h0, hlt⟩
          rw [← hDprod] at hlt
          exact ⟨h0, by simpa [V] using hlt⟩)
    let eVstrip := physicalHmsosStripCarrierEquiv n Θ₁ Θ₂ L
      (P := fun H : HClass n Θ₁ Θ₂ =>
        0 ≤ V H ∧ V H < verticalVolumeStep n * (mV : ℤ))
      (by
        intro H
        constructor
        · rintro ⟨h0, hlt⟩
          rw [hVprod] at hlt
          exact ⟨h0, by simpa [V] using hlt⟩
        · rintro ⟨h0, hlt⟩
          rw [← hVprod] at hlt
          exact ⟨h0, by simpa [V] using hlt⟩)
    have hDfiber (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
        {H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
          Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H.1 = q} ≃ Fin mD := by
      exact (orbitStripFiberTransport
        (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) eDstrip (by intro H; rfl) q).symm.trans
        (orbitStripFiberEquiv
          (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
          (diagonalAction n Θ₁ Θ₂) V
          (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)
          mD (by exact_mod_cast hN₀)
          (diagonalAction_volume n Θ₁ Θ₂)
          (diagonalAction_id n Θ₁ Θ₂)
          (diagonalAction_comp n Θ₁ Θ₂)
          (diagonalOrbitSetoid_eq_action n Θ₁ Θ₂)
          drep (diagonalWindowRepresentative_class n Θ₁ Θ₂)
          (diagonalWindowRepresentative_window n Θ₁ Θ₂) q)
    have hVfiber (q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂) :
        {H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
          Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂) H.1 = q} ≃ Fin mV := by
      exact (orbitStripFiberTransport
        (physicalHmsosVerticalSetoid n Θ₁ Θ₂) eVstrip (by intro H; rfl) q).symm.trans
        (orbitStripFiberEquiv
          (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
          (verticalAction n Θ₁ Θ₂) V (verticalVolumeStep n) mV
          (verticalVolumeStep_pos n)
          (verticalAction_volume n Θ₁ Θ₂)
          (verticalAction_id n Θ₁ Θ₂)
          (verticalAction_comp n Θ₁ Θ₂)
          (by intro H K; rfl) vrep
          (verticalWindowRepresentative_class n Θ₁ Θ₂)
          (verticalWindowRepresentative_window n Θ₁ Θ₂) q)
    have hDStrip := orbitStrip_tsum_eq
      (physicalHmsosDiagonalSetoid n Θ₁ Θ₂)
      (diagonalAction n Θ₁ Θ₂) V
      (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)
      mD (by exact_mod_cast hN₀)
      (diagonalAction_volume n Θ₁ Θ₂)
      (diagonalAction_id n Θ₁ Θ₂)
      (diagonalAction_comp n Θ₁ Θ₂)
      (diagonalOrbitSetoid_eq_action n Θ₁ Θ₂)
      drep (diagonalWindowRepresentative_class n Θ₁ Θ₂)
      (diagonalWindowRepresentative_window n Θ₁ Θ₂)
      w (diagonalWeight_invariant β n Θ₁ Θ₂)
      (physicalWeight_nonneg β n Θ₁ Θ₂)
      (hDBaseSummable L hL hDvd hVvd)
    have hVStrip := orbitStrip_tsum_eq
      (physicalHmsosVerticalSetoid n Θ₁ Θ₂)
      (verticalAction n Θ₁ Θ₂) V (verticalVolumeStep n) mV
      (verticalVolumeStep_pos n)
      (verticalAction_volume n Θ₁ Θ₂)
      (verticalAction_id n Θ₁ Θ₂)
      (verticalAction_comp n Θ₁ Θ₂)
      (by intro H K; rfl) vrep
      (verticalWindowRepresentative_class n Θ₁ Θ₂)
      (verticalWindowRepresentative_window n Θ₁ Θ₂)
      w (verticalWeight_invariant β n Θ₁ Θ₂)
      (physicalWeight_nonneg β n Θ₁ Θ₂) hbaseV
    have hDsum : physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
        (mD : ℝ) * physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
      have hstrip : physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
          (mD : ℝ) * ∑' q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂, w (drep q) := by
        have htransport :
            (∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L, w H.1) =
              ∑' H : {H : HClass n Θ₁ Θ₂ //
                0 ≤ V H ∧ V H <
                  (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * (mD : ℤ)},
                w H.1 := by
          calc
            _ = ∑' H : {H : HClass n Θ₁ Θ₂ //
                0 ≤ V H ∧ V H <
                  (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * (mD : ℤ)},
                w (eDstrip H).1 := (eDstrip.tsum_eq (fun H => w H.1)).symm
            _ = _ := by
              apply tsum_congr
              intro H
              rfl
        calc
          physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
              ∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L, w H.1 := rfl
          _ = ∑' H : {H : HClass n Θ₁ Θ₂ //
                0 ≤ V H ∧ V H <
                  (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) * (mD : ℤ)},
                w H.1 := htransport
          _ = (mD : ℝ) * ∑' q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂,
                w (drep q) := hDStrip
      calc
        physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
            (mD : ℝ) * ∑' q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂, w (drep q) := hstrip
        _ = (mD : ℝ) * physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
          rw [hbaseD_tsum]
    have hVsum : physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
        (mV : ℝ) * physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
      have hstrip : physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
          (mV : ℝ) * ∑' q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂, w (vrep q) := by
        have htransport :
            (∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L, w H.1) =
              ∑' H : {H : HClass n Θ₁ Θ₂ //
                0 ≤ V H ∧ V H < verticalVolumeStep n * (mV : ℤ)}, w H.1 := by
          calc
            _ = ∑' H : {H : HClass n Θ₁ Θ₂ //
                0 ≤ V H ∧ V H < verticalVolumeStep n * (mV : ℤ)},
                w (eVstrip H).1 := (eVstrip.tsum_eq (fun H => w H.1)).symm
            _ = _ := by
              apply tsum_congr
              intro H
              rfl
        calc
          physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
              ∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L, w H.1 := rfl
          _ = ∑' H : {H : HClass n Θ₁ Θ₂ //
                0 ≤ V H ∧ V H < verticalVolumeStep n * (mV : ℤ)}, w H.1 := htransport
          _ = (mV : ℝ) * ∑' q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂,
                w (vrep q) := hVStrip
      calc
        physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
            (mV : ℝ) * ∑' q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂, w (vrep q) := hstrip
        _ = (mV : ℝ) * physicalHmsosAtomPartition β n Θ₁ Θ₂ := by
          rw [hbaseV_tsum]
    exact ⟨(fun q => ⟨by simpa [mD] using hDfiber q⟩),
      (fun q => ⟨by simpa [mV] using hVfiber q⟩),
      hDsum, hVsum⟩
  refine ⟨hroot, ?_, hCommonStrip, ?_⟩
  · simpa only [w, physicalHmsosHeightClassWeight] using hsector₀
  · let L₀ := N₀ * nSq
    have hDvd : N₀ ∣ L₀ := ⟨nSq, rfl⟩
    have hVdvd : nSq ∣ L₀ := ⟨N₀, by dsimp [L₀]; rw [Nat.mul_comm]⟩
    have hstrip := (show 0 < L₀ from by dsimp [L₀]; exact Nat.mul_pos hN₀ hnSq)
    have hcounts := hCommonStrip L₀ hstrip hDvd hVdvd
    rcases hcounts with ⟨_hDfiber, _hVfiber, hDsum, hVsum⟩
    have hquotD : L₀ / N₀ = nSq := by
      dsimp [L₀]
      rw [Nat.mul_comm N₀ nSq]
      exact Nat.mul_div_left nSq hN₀
    have hquotV : L₀ / nSq = N₀ := by
      dsimp [L₀]
      exact Nat.mul_div_left N₀ hnSq
    have hcoef : (N₀ : ℝ) * physicalHmsosAtomPartition β n Θ₁ Θ₂ =
        (nSq : ℝ) * physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
      have hD := congrArg (fun x : ℝ => x) hDsum
      have hV := congrArg (fun x : ℝ => x) hVsum
      rw [hquotD] at hD
      rw [hquotV] at hV
      linarith
    have hN₀ne : (N₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN₀)
    calc
      physicalHmsosAtomPartition β n Θ₁ Θ₂ =
          ((N₀ : ℝ) * physicalHmsosAtomPartition β n Θ₁ Θ₂) / (N₀ : ℝ) := by
            field_simp
      _ = ((nSq : ℝ) * physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂) /
          (N₀ : ℝ) := by rw [hcoef]
      _ = ((nSq : ℝ) / (N₀ : ℝ)) *
          physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by ring

/-!
## `prop:history-rooting#strip-counting`

Lean statement (verbatim):

```lean
theorem physicalHmsos_strip_counting (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂) ∧
    Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ =>
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1) ∧
    (∀ L : ℕ, 0 < L →
      physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ ∣ L →
      physicalHmsosVerticalVolumePeriod n ∣ L →
      (∀ q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂,
        Nonempty ({H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
          Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H.1 = q} ≃
            Fin (L / physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂))) ∧
      (∀ q : PhysicalHmsosVerticalOrbit n Θ₁ Θ₂,
        Nonempty ({H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L //
          Quotient.mk (physicalHmsosVerticalSetoid n Θ₁ Θ₂) H.1 = q} ≃
            Fin (L / physicalHmsosVerticalVolumePeriod n))) ∧
      physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
          ((L / physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℕ) : ℝ) *
            physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ ∧
      physicalHmsosVolumeStripPartition β n Θ₁ Θ₂ L =
          ((L / physicalHmsosVerticalVolumePeriod n : ℕ) : ℝ) *
            physicalHmsosAtomPartition β n Θ₁ Θ₂) ∧
    physicalHmsosAtomPartition β n Θ₁ Θ₂ =
      ((physicalHmsosVerticalVolumePeriod n : ℝ) /
        (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ)) *
          physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂
```

Source clause mapping:
- Positive inverse temperature and fixed periods: `(β : ℝ)`, `hβ : 0 < β`, and
  `(n Θ₁ Θ₂ : ℕ+)` at the start of the declaration.
- Positive common multiple `L` of `N₀` and `n²`: the quantifier and three hypotheses
  `∀ L`, `0 < L`, `N₀ ∣ L`, and `n² ∣ L`.
- Count all heights with `0 ≤ V(H) < L`: each orbit-fiber equivalence is over
  `PhysicalHmsosVolumeStrip n Θ₁ Θ₂ L`, and the weighted sum is
  `physicalHmsosVolumeStripPartition ... L`.
- Each `τ_d` orbit has `L/N₀` representatives: the first `Nonempty` equivalence to
  `Fin (L / physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂)`.
- Each `τ_{e₃}` orbit has `L/n²` representatives: the second `Nonempty` equivalence to
  `Fin (L / physicalHmsosVerticalVolumePeriod n)`.
- The strip weighted count equals both orbit sums: the two strip-partition identities in the
  quantified conclusion.
- The finite rooted partition sum recorded as the prior bound: the first summability conjunct,
  established from `physicalHmsos_partition_finiteness`.
- Finiteness of the diagonal-sector sum: the second summability conjunct.
- The physical partition ratio: the final equality between the atom partition and diagonal-sector
  partition.

The source's `∑_M Z_{β,φ_M}` is represented by the tsum on the dependent disjoint union of
`rootingT1Preimages`, exactly the carrier `RootingVolumeExactPreimageSum` from the rooting-volume bijection.
-/

end TiltedIsing.Impl.Transfer

end
