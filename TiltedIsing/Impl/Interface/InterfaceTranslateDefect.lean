-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceJointLaw
public import TiltedIsing.Impl.Interface.CompleteHistory
public import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction

/-! # General cube translation of axis defects and of complete interface histories

The proof of Proposition 6.19 [`prop:physical-interface-law`] (translation of interfaces) and the history data of
Definition 3.13 [`def:two-step-history`]; §3.3.3 [`sec:interface-components`].  For `u : Cube` the translate of a configuration is
`physicalInterfaceCubeTranslate u σ = fun c => σ (c - u)`.  This file defines, for an arbitrary vector
`u` (the diagonal versions `(K,K,K)` live in `Sos/SosDiagonalTranslationAction.lean`), the translate of
an axis defect (configuration, quotient support moved by the projected vector `axisPlanePoint i u`),
of a family of defects (images; separation, combination and Tetris commute with the translation), of
two-step histories and of complete interface histories over a reference `φ'` whose underlying spin is
the translate of the reference `φ` (`φ'.1 = τ_u φ.1`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical

noncomputable section

/-- Translation of a tilted periodic configuration by a cube vector stays tilted periodic (with an
enlarged slab cutoff); the proof is that of `physicalInterfaceCubeTranslateAction`
(`Transfer/PhysicalInterfaceJointLaw.lean`). -/
theorem interfaceCubeTranslate_mem_tiltedConfigs {n Θ₁ Θ₂ : ℕ+} {N : ℕ} {σ : Cube → Bool}
    (hN : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) (v : Cube) :
    ∃ N' : ℕ, physicalInterfaceCubeTranslate v σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N' := by
  let B : ℕ := v.1.natAbs * (Θ₁ : ℕ) + v.2.1.natAbs * (Θ₂ : ℕ) + v.2.2.natAbs
  let N' := N + B
  let δ : ℝ := -((v.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1 +
    ((Θ₂ : ℕ) : ℝ) / (n : ℕ) * v.2.1)
  have habs1 : |(v.1 : ℝ)| = (v.1.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs v.1]
    rfl
  have habs2 : |(v.2.1 : ℝ)| = (v.2.1.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs v.2.1]
    rfl
  have habs3 : |(v.2.2 : ℝ)| = (v.2.2.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs v.2.2]
    rfl
  have hnpos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.property
  have htheta1 : (0 : ℝ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.property
  have htheta2 : (0 : ℝ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.property
  have hnreal : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.property
  have hcoeff1 : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ (Θ₁ : ℕ) := by
    rw [div_le_iff₀ hnpos]
    nlinarith
  have hcoeff2 : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ (Θ₂ : ℕ) := by
    rw [div_le_iff₀ hnpos]
    nlinarith
  have hδ : |δ| ≤ (B : ℝ) := by
    have hpart1 : |((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1| ≤
        (Θ₁ : ℕ) * (v.1.natAbs : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), habs1]
      exact mul_le_mul_of_nonneg_right hcoeff1 (by positivity)
    have hpart2 : |((Θ₂ : ℕ) : ℝ) / (n : ℕ) * v.2.1| ≤
        (Θ₂ : ℕ) * (v.2.1.natAbs : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), habs2]
      exact mul_le_mul_of_nonneg_right hcoeff2 (by positivity)
    change abs (-((v.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1 +
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ) * v.2.1)) ≤ (B : ℝ)
    rw [abs_neg]
    calc
      |(v.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1 +
          ((Θ₂ : ℕ) : ℝ) / (n : ℕ) * v.2.1| ≤
        |(v.2.2 : ℝ)| +
          |((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1| +
          |((Θ₂ : ℕ) : ℝ) / (n : ℕ) * v.2.1| := by
            calc
              _ ≤ |(v.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1| +
                  |((Θ₂ : ℕ) : ℝ) / (n : ℕ) * v.2.1| := abs_add_le _ _
              _ ≤ _ := add_le_add_left
                (abs_add_le (v.2.2 : ℝ) (((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1)) _
      _ ≤ (v.2.2.natAbs : ℝ) + (Θ₁ : ℕ) * (v.1.natAbs : ℝ) +
          (Θ₂ : ℕ) * (v.2.1.natAbs : ℝ) := by
            rw [habs3]
            have hfirst : (v.2.2.natAbs : ℝ) +
                |((Θ₁ : ℕ) : ℝ) / (n : ℕ) * v.1| ≤
                (v.2.2.natAbs : ℝ) + (Θ₁ : ℕ) * (v.1.natAbs : ℝ) :=
              add_le_add_right hpart1 _
            exact add_le_add hfirst hpart2
      _ = (B : ℝ) := by simp [B, Nat.cast_add, Nat.cast_mul]; ring
  have hNreal : (N' : ℝ) = (N : ℝ) + (B : ℝ) := by simp [N']
  have hmem : physicalInterfaceCubeTranslate v σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      have hp := hN.1 (c - v)
      have hcoord₁ :
          ((c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) - v) =
          (c - v) + (((n : ℕ) : ℤ), (0 : ℤ), -((Θ₁ : ℕ) : ℤ)) := by
        ext <;> simp [Prod.sub_def, Prod.add_def] <;> omega
      have hcoord₂ :
          ((c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) - v) =
          (c - v) + ((0 : ℤ), ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
        ext <;> simp [Prod.sub_def, Prod.add_def] <;> omega
      constructor
      · change σ ((c.1 + ((n : ℕ) : ℤ), c.2.1,
          c.2.2 - ((Θ₁ : ℕ) : ℤ)) - v) = σ (c-v)
        rw [hcoord₁]
        simpa [Prod.add_def, sub_eq_add_neg] using hp.1
      · change σ ((c.1, c.2.1 + ((n : ℕ) : ℤ),
          c.2.2 - ((Θ₂ : ℕ) : ℤ)) - v) = σ (c-v)
        rw [hcoord₂]
        simpa [Prod.add_def, sub_eq_add_neg] using hp.2
    · intro c hc
      have hhc := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N' c).mp hc
      have hshift : interfaceTiltedHeight n Θ₁ Θ₂ (c-v) =
          interfaceTiltedHeight n Θ₁ Θ₂ c + δ := by
          simp [interfaceTiltedHeight, δ, Prod.sub_def]
          ring
      rw [hNreal] at hhc
      have hheight : interfaceTiltedHeight n Θ₁ Θ₂ (c-v) < -(N : ℝ) := by
        rw [hshift]
        have hδupper : δ ≤ (B : ℝ) := (le_abs_self δ).trans hδ
        linarith
      have hbottom := hN.2.1 (c-v)
        ((inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N (c-v)).mpr hheight)
      simpa [physicalInterfaceCubeTranslate] using hbottom
    · intro c hc
      have hhc := (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N' c).mp hc
      have hshift : interfaceTiltedHeight n Θ₁ Θ₂ (c-v) =
          interfaceTiltedHeight n Θ₁ Θ₂ c + δ := by
          simp [interfaceTiltedHeight, δ, Prod.sub_def]
          ring
      rw [hNreal] at hhc
      have hheight : (N : ℝ) < interfaceTiltedHeight n Θ₁ Θ₂ (c-v) := by
        rw [hshift]
        have hδlower : -(B : ℝ) ≤ δ := (neg_le_neg hδ).trans (neg_abs_le δ)
        linarith
      have htop := hN.2.2 (c-v)
        ((inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N (c-v)).mpr hheight)
      simpa [physicalInterfaceCubeTranslate] using htop
  exact ⟨N', hmem⟩

/-- Sorting commutes with cubic translations on the tilted periodic configurations. -/
theorem interfaceTranslate_tetris {n Θ₁ Θ₂ : ℕ+} {N : ℕ} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) (v : Cube) (i : Fin 3) :
    tetris i (physicalInterfaceCubeTranslate v σ) =
      physicalInterfaceCubeTranslate v (tetris i σ) := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N σ hσ i
  funext c
  have ht := tetris_translate i σ hends (-v) c
  change tetris i (fun x => σ (x + -v)) c = tetris i σ (c + -v) at ht
  change tetris i (fun x => σ (x - v)) c = tetris i σ (c - v)
  convert ht using 1 <;> congr 1 <;> ext <;>
    simp [Prod.sub_def, Prod.add_def, sub_eq_add_neg]

theorem interfaceAxisPlanePoint_add (i : Fin 3) (c u : Cube) :
    axisPlanePoint i (c + u) = axisPlanePoint i c + axisPlanePoint i u := by
  fin_cases i <;> simp [axisPlanePoint, Prod.add_def]

theorem interfaceAxisPlanePoint_sub (i : Fin 3) (c u : Cube) :
    axisPlanePoint i (c - u) = axisPlanePoint i c - axisPlanePoint i u := by
  fin_cases i <;> simp [axisPlanePoint, Prod.sub_def]

/-- The transverse quotient support moved by the projected translation vector. -/
def interfaceAxisSupportTranslate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (u : Cube)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Set (AxisSquareTorus n Θ₁ Θ₂ i) :=
  {q | q - (QuotientAddGroup.mk (axisPlanePoint i u) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D}

theorem mem_axisSupportLift_interfaceTranslate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (u : Cube)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (x : Square) :
    x ∈ axisSupportLift i (interfaceAxisSupportTranslate i u D) ↔
      x - axisPlanePoint i u ∈ axisSupportLift i D := by
  change (QuotientAddGroup.mk x - QuotientAddGroup.mk (axisPlanePoint i u) :
      AxisSquareTorus n Θ₁ Θ₂ i) ∈ D ↔
    (QuotientAddGroup.mk (x - axisPlanePoint i u) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
  rw [QuotientAddGroup.mk_sub]

theorem axisQuotientSqStarAdj_add_mk {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (a : Square)
    {q r : AxisSquareTorus n Θ₁ Θ₂ i} (h : AxisQuotientSqStarAdj i q r) :
    AxisQuotientSqStarAdj i (q + QuotientAddGroup.mk a) (r + QuotientAddGroup.mk a) := by
  obtain ⟨x, y, hx, hy, hadj⟩ := h
  refine ⟨x + a, y + a, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_add, hx]
  · rw [QuotientAddGroup.mk_add, hy]
  · obtain ⟨hne, hd⟩ := hadj
    refine ⟨fun h => hne (add_right_cancel h), ?_⟩
    simpa [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using hd

theorem axisQuotientSqStarAdj_sub_mk {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (a : Square)
    {q r : AxisSquareTorus n Θ₁ Θ₂ i} (h : AxisQuotientSqStarAdj i q r) :
    AxisQuotientSqStarAdj i (q - QuotientAddGroup.mk a) (r - QuotientAddGroup.mk a) := by
  have := axisQuotientSqStarAdj_add_mk i (-a) h
  simpa [sub_eq_add_neg, QuotientAddGroup.mk_neg] using this

theorem axisQuotientSqStarConnected_interfaceTranslate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (u : Cube)
    {D : Set (AxisSquareTorus n Θ₁ Θ₂ i)} (hD : AxisQuotientSqStarConnected i D) :
    AxisQuotientSqStarConnected i (interfaceAxisSupportTranslate i u D) := by
  intro q r hq hr
  let b : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i u)
  have key : Relation.ReflTransGen (fun a c => a ∈ interfaceAxisSupportTranslate i u D ∧
      c ∈ interfaceAxisSupportTranslate i u D ∧ AxisQuotientSqStarAdj i a c)
      ((q - b) + b) ((r - b) + b) :=
    Relation.ReflTransGen.lift (fun s : AxisSquareTorus n Θ₁ Θ₂ i => s + b)
      (p := fun a c => a ∈ interfaceAxisSupportTranslate i u D ∧
        c ∈ interfaceAxisSupportTranslate i u D ∧ AxisQuotientSqStarAdj i a c)
      (fun s t h => ⟨by change s + b - b ∈ D; rw [add_sub_cancel_right]; exact h.1,
        by change t + b - b ∈ D; rw [add_sub_cancel_right]; exact h.2.1,
        axisQuotientSqStarAdj_add_mk i _ h.2.2⟩) (q - b) (r - b) (hD (q - b) (r - b) hq hr)
  rwa [sub_add_cancel, sub_add_cancel] at key

theorem axisFiber_interfaceTranslate {i : Fin 3} (u : Cube) (σ : Cube → Bool) (v : Square) :
    axisDefectSupport.axisFiber i (physicalInterfaceCubeTranslate u σ)
        (v + axisPlanePoint i u) =
      fun z => axisDefectSupport.axisFiber i σ v (z - cubeCoord u i) := by
  funext z
  fin_cases i <;>
    simp [axisDefectSupport.axisFiber, axisDefectSupport.axisFiberBase, fiber, setCubeCoord,
      cubeCoord, axisPlanePoint, physicalInterfaceCubeTranslate, Prod.add_def, Prod.sub_def]

theorem mem_axisDefectSupport_interfaceTranslate {i : Fin 3} (u : Cube) (σ φ : Cube → Bool)
    (x : Square) :
    x ∈ axisDefectSupport i (physicalInterfaceCubeTranslate u σ)
        (physicalInterfaceCubeTranslate u φ) ↔
      x - axisPlanePoint i u ∈ axisDefectSupport i σ φ := by
  have hx : x = (x - axisPlanePoint i u) + axisPlanePoint i u := by abel
  change axisDefectSupport.axisFiber i (physicalInterfaceCubeTranslate u σ) x ≠
      axisDefectSupport.axisFiber i (physicalInterfaceCubeTranslate u φ) x ↔
    axisDefectSupport.axisFiber i σ (x - axisPlanePoint i u) ≠
      axisDefectSupport.axisFiber i φ (x - axisPlanePoint i u)
  conv_lhs => rw [hx, axisFiber_interfaceTranslate, axisFiber_interfaceTranslate]
  constructor
  · intro h h'
    exact h (by rw [h'])
  · intro h h'
    apply h
    funext z
    have := congrFun h' (z + cubeCoord u i)
    simpa using this

/-- The translate of an axis defect over the translated reference `φ'`. -/
def interfaceTranslateAxisDefect {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ φ' : Cube → Bool} (u : Cube)
    (hφ : φ' = physicalInterfaceCubeTranslate u φ) (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    AxisTorusDefect n Θ₁ Θ₂ i φ' where
  configuration := physicalInterfaceCubeTranslate u d.configuration
  support := interfaceAxisSupportTranslate i u d.support
  periodicBubbleFree :=
    (physicalInterfaceCubeTranslateAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) u
      ⟨d.configuration, d.periodicBubbleFree⟩).2
  tetrisImage := by
    obtain ⟨M, hM, -⟩ := d.periodicBubbleFree
    rw [hφ, interfaceTranslate_tetris hM u i, d.tetrisImage]
  supportLiftEq := by
    ext x
    rw [hφ, mem_axisSupportLift_interfaceTranslate, ← d.supportLiftEq]
    exact mem_axisDefectSupport_interfaceTranslate u d.configuration φ x
  connected := axisQuotientSqStarConnected_interfaceTranslate i u d.connected

@[simp] theorem interfaceTranslateAxisDefect_configuration {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ φ' : Cube → Bool} (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (interfaceTranslateAxisDefect u hφ d).configuration =
      physicalInterfaceCubeTranslate u d.configuration := rfl

@[simp] theorem interfaceTranslateAxisDefect_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ φ' : Cube → Bool} (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (interfaceTranslateAxisDefect u hφ d).support = interfaceAxisSupportTranslate i u d.support :=
  rfl

/-- A defect is determined by its configuration over a fixed reference. -/
theorem AxisTorusDefect_ext_configuration {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    {d e : AxisTorusDefect n Θ₁ Θ₂ i φ} (h : d.configuration = e.configuration) : d = e := by
  have hlift : axisSupportLift i d.support = axisSupportLift i e.support := by
    rw [← d.supportLiftEq, ← e.supportLiftEq, h]
  have hs : d.support = e.support :=
    (Set.preimage_injective.mpr QuotientAddGroup.mk_surjective) hlift
  obtain ⟨c1, s1, _, _, _, _⟩ := d
  obtain ⟨c2, s2, _, _, _, _⟩ := e
  simp only at h hs
  subst h
  subst hs
  rfl

theorem interfaceTranslateAxisDefect_injective {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ φ' : Cube → Bool}
    (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ) :
    Function.Injective (interfaceTranslateAxisDefect (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (i := i) u hφ) := by
  intro d e h
  apply AxisTorusDefect_ext_configuration
  funext c
  have := congrFun (congrArg AxisTorusDefect.configuration h) (c + u)
  simpa [physicalInterfaceCubeTranslate] using this

/-- The translate of a finite family of defects. -/
def interfaceTranslateDefectFamily {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ φ' : Cube → Bool} (u : Cube)
    (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ') :=
  D.image (interfaceTranslateAxisDefect u hφ)

theorem interfaceTranslateDefectFamily_supportsNonempty {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ φ' : Cube → Bool} (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (h : ∀ d ∈ D, d.support.Nonempty) :
    ∀ d ∈ interfaceTranslateDefectFamily u hφ D, d.support.Nonempty := by
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  obtain ⟨q, hq⟩ := h d hd
  refine ⟨q + QuotientAddGroup.mk (axisPlanePoint i u), ?_⟩
  simpa [interfaceAxisSupportTranslate] using hq

theorem interfaceTranslateDefectFamily_separated {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ φ' : Cube → Bool} (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hD : AxisDefectFamilySeparated D) :
    AxisDefectFamilySeparated (interfaceTranslateDefectFamily u hφ D) := by
  intro d' hd' e' he' hne q hq r hr
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  have hde : d ≠ e := fun h => hne (by rw [h])
  rintro (hqr | hadj)
  · exact hD d hd e he hde _ hq _ hr (Or.inl (by rw [hqr]))
  · exact hD d hd e he hde _ hq _ hr (Or.inr (axisQuotientSqStarAdj_sub_mk i _ hadj))

theorem combineAxisDefectFamily_interfaceTranslate {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ φ' : Cube → Bool} (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hD : AxisDefectFamilySeparated D) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ' (interfaceTranslateDefectFamily u hφ D)
        (interfaceTranslateDefectFamily_separated u hφ D hD) =
      physicalInterfaceCubeTranslate u (combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD) := by
  funext c
  have hq : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) -
      QuotientAddGroup.mk (axisPlanePoint i u) =
        QuotientAddGroup.mk (axisPlanePoint i (c - u)) := by
    rw [interfaceAxisPlanePoint_sub, QuotientAddGroup.mk_sub]
  change _ = combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD (c - u)
  by_cases h : ∃ d ∈ D, (QuotientAddGroup.mk (axisPlanePoint i (c - u)) :
      AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
  · obtain ⟨d, hd, hdq⟩ := h
    rw [combineAxisDefectFamily_eq_configuration_of_support D hD d hd (c - u) hdq,
      combineAxisDefectFamily_eq_configuration_of_support (interfaceTranslateDefectFamily u hφ D) _
        (interfaceTranslateAxisDefect u hφ d)
        (show interfaceTranslateAxisDefect u hφ d ∈ interfaceTranslateDefectFamily u hφ D from
          Finset.mem_image_of_mem _ hd) c
        (by change _ - _ ∈ d.support; rw [hq]; exact hdq)]
    rfl
  · simp only [not_exists, not_and] at h
    rw [combineAxisDefectFamily_eq_reference_of_no_support D hD (c - u) h,
      combineAxisDefectFamily_eq_reference_of_no_support (interfaceTranslateDefectFamily u hφ D) _ c ?_]
    · rw [hφ]; rfl
    · intro d' hd' hmem
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
      apply h d hd
      change _ - _ ∈ d.support at hmem
      rwa [hq] at hmem

/-! ## Statement

Source: Definition 3.13 [`def:two-step-history`] (inverse-step defects, patch combination), the proof of Proposition 6.19 [`prop:physical-interface-law`].
Lean: `interfaceTranslateAxisDefect u hφ d` (translate of an `AxisTorusDefect` over the reference
`φ' = tau_u φ`), `interfaceTranslateDefectFamily`, `interfaceTranslateDefectFamily_separated`,
`combineAxisDefectFamily_interfaceTranslate` (the patch of the translated family is the translated
patch).  `u : Cube` arbitrary (the diagonal versions `(K,K,K)` of
`Sos/SosDiagonalTranslationAction.lean` are special cases); the quotient support moves by the class of
the projected vector `axisPlanePoint i u`.  No premises beyond `hφ : φ' = tau_u φ`; no constants. -/

end

end TiltedIsing.Impl.Interface

end
