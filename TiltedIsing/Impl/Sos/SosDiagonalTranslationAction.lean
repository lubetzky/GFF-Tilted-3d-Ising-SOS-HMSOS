-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityAndBound
public import TiltedIsing.Impl.Interface.TranslateRange
public import TiltedIsing.Impl.Interface.TranslateColumns
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Interface.TranslateBoundary
public import TiltedIsing.Impl.PhaseTree.Finiteness
public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern

import Mathlib.Tactic

/-! # Diagonal lift translation of SOS defects and histories

The action convention is fixed in `SosMixedEnvelopesLocalityAndBound`:
`τ_K σ(c) = σ(c - (K,K,K))`. A geometric feature therefore moves by
`+(K,K,K)`. The transverse quotient support moves by its projected `(K,K)` shift.
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

local instance sosDiagonalTranslationTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The transverse projection of the common diagonal lift displacement. -/
def sosMixedAxisPlaneShift (i : Fin 3) (K : ℤ) : Square := (K, K)

theorem axisPlanePoint_add_diagonal (i : Fin 3) (K : ℤ) (c : Cube) :
    axisPlanePoint i (c + sosMixedLiftTranslation K) =
      axisPlanePoint i c + sosMixedAxisPlaneShift i K := by
  fin_cases i <;> simp [axisPlanePoint, sosMixedLiftTranslation,
    sosMixedAxisPlaneShift, Prod.add_def]

/-- Translation of one transverse quotient square by the projected lift displacement. -/
def sosMixedAxisQuotientTranslate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    (q : AxisSquareTorus n Θ₁ Θ₂ i) : AxisSquareTorus n Θ₁ Θ₂ i :=
  q + QuotientAddGroup.mk (sosMixedAxisPlaneShift i K)

/-- Translation of a transverse support set by `(K,K)`. -/
def sosMixedAxisSupportTranslate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) : Set (AxisSquareTorus n Θ₁ Θ₂ i) :=
  sosMixedAxisQuotientTranslate i K '' D

/-- Translation of a lifted square set in the covering plane. -/
def sosMixedPlaneSupportTranslate (i : Fin 3) (K : ℤ) (D : Set Square) : Set Square :=
  (fun x => x + sosMixedAxisPlaneShift i K) '' D

theorem mem_sosMixedPlaneSupportTranslate_iff (i : Fin 3) (K : ℤ)
    (D : Set Square) (x : Square) :
    x ∈ sosMixedPlaneSupportTranslate i K D ↔
      x - sosMixedAxisPlaneShift i K ∈ D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hcoord : (y + sosMixedAxisPlaneShift i K) -
        sosMixedAxisPlaneShift i K = y := by
      ext <;> simp [sosMixedAxisPlaneShift, Prod.add_def,
        Prod.sub_def, sub_eq_add_neg] <;> ring
    rw [hcoord]
    exact hy
  · intro hx
    refine ⟨x - sosMixedAxisPlaneShift i K, hx, ?_⟩
    ext <;> simp [sosMixedAxisPlaneShift, Prod.add_def, Prod.sub_def,
      sub_eq_add_neg]

def sosMixedAxisQuotientTranslate_equiv {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ) :
    AxisSquareTorus n Θ₁ Θ₂ i ≃ AxisSquareTorus n Θ₁ Θ₂ i where
  toFun := sosMixedAxisQuotientTranslate i K
  invFun := sosMixedAxisQuotientTranslate i (-K)
  left_inv q := by
    dsimp [sosMixedAxisQuotientTranslate]
    have hneg : QuotientAddGroup.mk (sosMixedAxisPlaneShift i (-K)) =
        -(QuotientAddGroup.mk (sosMixedAxisPlaneShift i K) :
          AxisSquareTorus n Θ₁ Θ₂ i) := by
      rw [show sosMixedAxisPlaneShift i (-K) =
        -sosMixedAxisPlaneShift i K by ext <;> simp [sosMixedAxisPlaneShift],
        QuotientAddGroup.mk_neg]
    rw [hneg]
    simp [add_assoc]
  right_inv q := by
    dsimp [sosMixedAxisQuotientTranslate]
    have hneg : QuotientAddGroup.mk (sosMixedAxisPlaneShift i (-K)) =
        -(QuotientAddGroup.mk (sosMixedAxisPlaneShift i K) :
          AxisSquareTorus n Θ₁ Θ₂ i) := by
      rw [show sosMixedAxisPlaneShift i (-K) =
        -sosMixedAxisPlaneShift i K by ext <;> simp [sosMixedAxisPlaneShift],
        QuotientAddGroup.mk_neg]
    rw [hneg]
    simp [add_assoc]

theorem mem_sosMixedAxisSupportTranslate_iff {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (q : AxisSquareTorus n Θ₁ Θ₂ i) :
    q ∈ sosMixedAxisSupportTranslate i K D ↔
      sosMixedAxisQuotientTranslate i (-K) q ∈ D := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    change sosMixedAxisQuotientTranslate i (-K)
      (sosMixedAxisQuotientTranslate i K r) ∈ D
    have hcancel := (sosMixedAxisQuotientTranslate_equiv i K).left_inv r
    change sosMixedAxisQuotientTranslate i (-K)
      (sosMixedAxisQuotientTranslate i K r) = r at hcancel
    rw [hcancel]
    exact hr
  · intro hq
    have hcancel := (sosMixedAxisQuotientTranslate_equiv i K).right_inv q
    change sosMixedAxisQuotientTranslate i K
      (sosMixedAxisQuotientTranslate i (-K) q) = q at hcancel
    exact ⟨sosMixedAxisQuotientTranslate i (-K) q, hq, hcancel⟩

private theorem axisQuotientSqStarAdj_translate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    {q r : AxisSquareTorus n Θ₁ Θ₂ i}
    (hadj : AxisQuotientSqStarAdj i q r) :
    AxisQuotientSqStarAdj i
      (sosMixedAxisQuotientTranslate i K q)
      (sosMixedAxisQuotientTranslate i K r) := by
    rcases hadj with ⟨x, y, hx, hy, hadj⟩
    refine ⟨x + sosMixedAxisPlaneShift i K,
      y + sosMixedAxisPlaneShift i K, ?_, ?_, ?_⟩
    · change (QuotientAddGroup.mk (x + sosMixedAxisPlaneShift i K) :
        AxisSquareTorus n Θ₁ Θ₂ i) = _
      rw [QuotientAddGroup.mk_add, hx]
      rfl
    · change (QuotientAddGroup.mk (y + sosMixedAxisPlaneShift i K) :
        AxisSquareTorus n Θ₁ Θ₂ i) = _
      rw [QuotientAddGroup.mk_add, hy]
      rfl
    rcases hadj with ⟨hne, hdist⟩
    constructor
    · intro heq
      apply hne
      apply Prod.ext
      · have h := congrArg Prod.fst heq
        simpa [Prod.add_def] using h
      · have h := congrArg Prod.snd heq
        simpa [Prod.add_def] using h
    · have hx : (x + sosMixedAxisPlaneShift i K).1 -
          (y + sosMixedAxisPlaneShift i K).1 = x.1 - y.1 := by
        simp [Prod.add_def]
      have hy : (x + sosMixedAxisPlaneShift i K).2 -
          (y + sosMixedAxisPlaneShift i K).2 = x.2 - y.2 := by
        simp [Prod.add_def]
      rw [hx, hy]
      exact hdist
theorem axisQuotientSqStarAdj_translate_iff {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    (q r : AxisSquareTorus n Θ₁ Θ₂ i) :
    AxisQuotientSqStarAdj i q r ↔
      AxisQuotientSqStarAdj i
        (sosMixedAxisQuotientTranslate i K q)
        (sosMixedAxisQuotientTranslate i K r) := by
  constructor
  · exact axisQuotientSqStarAdj_translate i K
  · intro h
    have h' := axisQuotientSqStarAdj_translate i (-K) h
    have hq := (sosMixedAxisQuotientTranslate_equiv i K).left_inv q
    have hr := (sosMixedAxisQuotientTranslate_equiv i K).left_inv r
    change sosMixedAxisQuotientTranslate i (-K)
      (sosMixedAxisQuotientTranslate i K q) = q at hq
    change sosMixedAxisQuotientTranslate i (-K)
      (sosMixedAxisQuotientTranslate i K r) = r at hr
    rw [hq, hr] at h'
    exact h'

private theorem reflTransGen_map {α β : Type*} (r : α → α → Prop) (s : β → β → Prop)
    (f : α → β) (hstep : ∀ a b, r a b → s (f a) (f b))
    {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hbc ih =>
      exact Relation.ReflTransGen.tail ih (hstep a b hbc)

theorem axisQuotientSqStarConnected_translate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    {D : Set (AxisSquareTorus n Θ₁ Θ₂ i)}
    (hD : AxisQuotientSqStarConnected i D) :
    AxisQuotientSqStarConnected i (sosMixedAxisSupportTranslate i K D) := by
  intro q r hq hr
  rcases (mem_sosMixedAxisSupportTranslate_iff i K D q).mp hq with hqD
  rcases (mem_sosMixedAxisSupportTranslate_iff i K D r).mp hr with hrD
  have hpath := hD _ _ hqD hrD
  have hmap := reflTransGen_map
    (fun a b => a ∈ D ∧ b ∈ D ∧ AxisQuotientSqStarAdj i a b)
    (fun a b => a ∈ sosMixedAxisSupportTranslate i K D ∧
      b ∈ sosMixedAxisSupportTranslate i K D ∧ AxisQuotientSqStarAdj i a b)
    (sosMixedAxisQuotientTranslate i K)
    (fun a b hab => ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2.1, rfl⟩,
      (axisQuotientSqStarAdj_translate_iff i K a b).mp hab.2.2⟩) hpath
  have hq' := (sosMixedAxisQuotientTranslate_equiv i K).right_inv q
  have hr' := (sosMixedAxisQuotientTranslate_equiv i K).right_inv r
  change sosMixedAxisQuotientTranslate i K
    (sosMixedAxisQuotientTranslate i (-K) q) = q at hq'
  change sosMixedAxisQuotientTranslate i K
    (sosMixedAxisQuotientTranslate i (-K) r) = r at hr'
  rw [hq', hr'] at hmap
  exact hmap

private theorem axisQuotient_mk_subShift {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    (x : Square) :
    (QuotientAddGroup.mk (x - sosMixedAxisPlaneShift i K) :
      AxisSquareTorus n Θ₁ Θ₂ i) =
        sosMixedAxisQuotientTranslate i (-K)
          (QuotientAddGroup.mk x) := by
  have hcoord : x - sosMixedAxisPlaneShift i K =
      x + sosMixedAxisPlaneShift i (-K) := by
    ext <;> simp [sosMixedAxisPlaneShift, Prod.sub_def,
      sub_eq_add_neg] <;> ring
  rw [hcoord, QuotientAddGroup.mk_add]
  rfl

theorem axisSupportLift_translate {n Θ₁ Θ₂ : ℕ+} (i : Fin 3) (K : ℤ)
    (D : Set (AxisSquareTorus n Θ₁ Θ₂ i)) :
    axisSupportLift i (sosMixedAxisSupportTranslate i K D) =
      sosMixedPlaneSupportTranslate i K (axisSupportLift i D) := by
  ext x
  constructor
  · intro hx
    change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈
      sosMixedAxisSupportTranslate i K D at hx
    have hq := (mem_sosMixedAxisSupportTranslate_iff i K D _).mp hx
    refine ⟨x - sosMixedAxisPlaneShift i K, ?_, ?_⟩
    · change (QuotientAddGroup.mk
        (x - sosMixedAxisPlaneShift i K) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ D
      rw [axisQuotient_mk_subShift]
      exact hq
    · ext <;> simp [sosMixedAxisPlaneShift, Prod.add_def,
        Prod.sub_def, sub_eq_add_neg] <;> ring
  · rintro ⟨y, hy, hxy⟩
    subst x
    change (QuotientAddGroup.mk
      (y + sosMixedAxisPlaneShift i K) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
        sosMixedAxisSupportTranslate i K D
    apply (mem_sosMixedAxisSupportTranslate_iff i K D _).mpr
    have hcoord : (y + sosMixedAxisPlaneShift i K) - sosMixedAxisPlaneShift i K = y := by
      ext <;> simp [sosMixedAxisPlaneShift, Prod.add_def, Prod.sub_def,
        sub_eq_add_neg] <;> ring
    rw [← axisQuotient_mk_subShift i K (y + sosMixedAxisPlaneShift i K), hcoord]
    exact hy

theorem axisFiber_translate {i : Fin 3} (K : ℤ) (σ : Cube → Bool) (v : Square) :
    axisDefectSupport.axisFiber i (sosMixedLiftTranslateConfiguration K σ)
        (v + sosMixedAxisPlaneShift i K) =
      fun z => axisDefectSupport.axisFiber i σ v (z - K) := by
  funext z
  fin_cases i <;>
    simp [axisDefectSupport.axisFiber, axisDefectSupport.axisFiberBase,
      fiber, setCubeCoord,
      sosMixedLiftTranslateConfiguration_apply, sosMixedAxisPlaneShift,
      sosMixedLiftTranslation, Prod.add_def, Prod.sub_def, sub_eq_add_neg]

theorem axisDefectSupport_translate {i : Fin 3} (K : ℤ)
    (σ φ : Cube → Bool) :
    axisDefectSupport i (sosMixedLiftTranslateConfiguration K σ)
        (sosMixedLiftTranslateConfiguration K φ) =
      sosMixedPlaneSupportTranslate i K (axisDefectSupport i σ φ) := by
  ext v
  rw [mem_sosMixedPlaneSupportTranslate_iff]
  change axisDefectSupport.axisFiber i
      (sosMixedLiftTranslateConfiguration K σ) v ≠
      axisDefectSupport.axisFiber i
        (sosMixedLiftTranslateConfiguration K φ) v ↔ _
  have hv : v = (v - sosMixedAxisPlaneShift i K) + sosMixedAxisPlaneShift i K := by
    ext <;> simp [sosMixedAxisPlaneShift, Prod.add_def, Prod.sub_def,
      sub_eq_add_neg]
  rw [hv, axisFiber_translate, axisFiber_translate]
  have hshift (f g : ℤ → Bool) :
      (fun z => f (z - K)) = (fun z => g (z - K)) ↔ f = g := by
    constructor
    · intro h
      funext z
      have := congrFun h (z + K)
      simpa using this
    · rintro rfl
      rfl
  simpa [axisDefectSupport, hshift]

private theorem sosMixedStarAdj_translate (K : ℤ) {a b : Cube}
    (h : TiltedIsing.StarAdj a b) :
    TiltedIsing.StarAdj (a + sosMixedLiftTranslation K)
      (b + sosMixedLiftTranslation K) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro hab
    apply hne
    apply Prod.ext
    · have hx := congrArg Prod.fst hab
      simpa [sosMixedLiftTranslation, Prod.add_def] using hx
    · apply Prod.ext
      · have hy := congrArg (fun x : Cube => x.2.1) hab
        simpa [sosMixedLiftTranslation, Prod.add_def] using hy
      · have hz := congrArg (fun x : Cube => x.2.2) hab
        simpa [sosMixedLiftTranslation, Prod.add_def] using hz
  · have hx : (a + sosMixedLiftTranslation K).1 -
        (b + sosMixedLiftTranslation K).1 = a.1 - b.1 := by
      simp [sosMixedLiftTranslation, Prod.add_def]
    have hy : (a + sosMixedLiftTranslation K).2.1 -
        (b + sosMixedLiftTranslation K).2.1 = a.2.1 - b.2.1 := by
      simp [sosMixedLiftTranslation, Prod.add_def]
    have hz : (a + sosMixedLiftTranslation K).2.2 -
        (b + sosMixedLiftTranslation K).2.2 = a.2.2 - b.2.2 := by
      simp [sosMixedLiftTranslation, Prod.add_def]
    rw [hx, hy, hz]
    exact hdist

private theorem sosMixedLiftTranslateStarPath (K : ℤ) (σ : Cube → Bool)
    {a b : Cube}
    (hp : Relation.ReflTransGen
      (fun x y => TiltedIsing.StarAdj x y ∧ σ y = σ a) a b) :
    Relation.ReflTransGen
      (fun x y => TiltedIsing.StarAdj x y ∧
        sosMixedLiftTranslateConfiguration K σ y =
          sosMixedLiftTranslateConfiguration K σ (a + sosMixedLiftTranslation K))
      (a + sosMixedLiftTranslation K) (b + sosMixedLiftTranslation K) := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y hxy hstep ih =>
      apply Relation.ReflTransGen.tail ih
      refine ⟨sosMixedStarAdj_translate K hstep.1, ?_⟩
      rw [sosMixedLiftTranslateConfiguration_apply,
        sosMixedLiftTranslateConfiguration_apply]
      have hy : (y + sosMixedLiftTranslation K) - sosMixedLiftTranslation K = y := by
        simp [sosMixedLiftTranslation, Prod.add_def, Prod.sub_def,
          sub_eq_add_neg]
      have ha : (a + sosMixedLiftTranslation K) - sosMixedLiftTranslation K = a := by
        simp [sosMixedLiftTranslation, Prod.add_def, Prod.sub_def,
          sub_eq_add_neg]
      rw [hy, ha]
      exact hstep.2

private theorem sosMixedVerticalRayPathTo (σ : Cube → Bool) (c target : Cube)
    (d : ℤ) (hd : d = -1 ∨ d = 1) (m : ℕ)
    (hs : ∀ j : ℕ, j ≤ m →
      σ (c + (0, 0, (j : ℤ) * d)) = σ target) :
    Relation.ReflTransGen
      (fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ target)
      c (c + (0, 0, (m : ℤ) * d)) := by
  induction m with
  | zero =>
      simpa [Prod.add_def] using
        (Relation.ReflTransGen.refl
          (r := fun a b => TiltedIsing.StarAdj a b ∧ σ b = σ target) (a := c))
  | succ m ih =>
      apply Relation.ReflTransGen.tail (ih (fun j hj => hs j (by omega)))
      refine ⟨?_, hs (m + 1) le_rfl⟩
      rcases hd with rfl | rfl <;>
        (constructor
         · intro hab
           have hz := congrArg (fun x : Cube => x.2.2) hab
           simp at hz
         · simp [TiltedIsing.StarAdj, Prod.add_def])

/-- Translation carries each no-bubble path with its spins. If the translated endpoint falls
inside the wider cutoff, a vertical segment in the original tail extends it to the new slab.
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`].) -/
theorem sosMixedLiftTranslate_bubbleFree
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (K : ℤ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ) :
    TiltedIsing.IsBubbleFree n Θ₁ Θ₂
      (M + ⌈|((K : ℝ) *
        (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
          ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊)
      (sosMixedLiftTranslateConfiguration K σ) := by
  let δ : ℝ := (K : ℝ) *
    (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
      ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ))
  let B : ℕ := ⌈|δ|⌉₊
  let N : ℕ := M + B
  have hB : |δ| ≤ (B : ℝ) := by exact_mod_cast Nat.le_ceil |δ|
  have hδlo : -(B : ℝ) ≤ δ := by
    have := neg_abs_le δ
    linarith
  have hδhi : δ ≤ (B : ℝ) := by
    have := le_abs_self δ
    linarith
  have hN : N = M + ⌈|((K : ℝ) *
      (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊ := by rfl
  change TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N
    (sosMixedLiftTranslateConfiguration K σ)
  intro c
  let c₀ := c - sosMixedLiftTranslation K
  obtain ⟨b, hp, hend⟩ := hNB c₀
  have hcol : σ b = σ c₀ := by
    induction hp with
    | refl => rfl
    | @tail x y hxy hstep ih => exact hstep.2
  have hcshift : c₀ + sosMixedLiftTranslation K = c := by
    ext <;> simp [c₀, sosMixedLiftTranslation, Prod.add_def,
      Prod.sub_def, sub_eq_add_neg]
  have hpath := sosMixedLiftTranslateStarPath K σ hp
  rw [hcshift] at hpath
  cases hcolor : σ c₀ with
  | true =>
      have hbslab : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M b := by
        simpa [hcolor] using hend
      have hbheight : interfaceTiltedHeight n Θ₁ Θ₂ b < -(M : ℝ) :=
        (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M b).mp hbslab
      let m : ℕ := 2 * B
      have hspin (j : ℕ) (hj : j ≤ m) :
          σ (b + (0, 0, -((j : ℤ)))) = true := by
        apply hσ.2.1
        apply (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M _).mpr
        rw [interfaceTiltedHeight_vertical]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hspinRay (j : ℕ) (hj : j ≤ m) :
          sosMixedLiftTranslateConfiguration K σ
            (b + sosMixedLiftTranslation K + (0, 0, -((j : ℤ)))) =
          sosMixedLiftTranslateConfiguration K σ c := by
        rw [sosMixedLiftTranslateConfiguration_apply,
          sosMixedLiftTranslateConfiguration_apply]
        have hleft : (b + sosMixedLiftTranslation K + (0, 0, -((j : ℤ)))) -
            sosMixedLiftTranslation K = b + (0, 0, -((j : ℤ))) := by
          ext <;> simp [sosMixedLiftTranslation, Prod.add_def, Prod.sub_def,
            sub_eq_add_neg] <;> ring
        have hright : c - sosMixedLiftTranslation K = c₀ := by
          simp [c₀, Prod.sub_def, sosMixedLiftTranslation, sub_eq_add_neg]
        rw [hleft, hright, hspin j hj]
        rw [hcolor]
      have htranslated :
          sosMixedLiftTranslateConfiguration K σ c = true := by
        simpa [sosMixedLiftTranslateConfiguration_apply, c₀] using hcolor
      let ray := sosMixedVerticalRayPathTo
        (sosMixedLiftTranslateConfiguration K σ)
        (b + sosMixedLiftTranslation K) c (-1) (Or.inl rfl) m (by
          intro j hj
          simpa [mul_neg, mul_one] using hspinRay j hj)
      have hcombined := hpath.trans ray
      have hendheight : interfaceTiltedHeight n Θ₁ Θ₂
          (b + sosMixedLiftTranslation K + (0, 0, -((m : ℤ)))) < -(N : ℝ) := by
        have hshift := sosMixedLiftTranslateHeight n Θ₁ Θ₂ K b
        rw [interfaceTiltedHeight_vertical]
        have : interfaceTiltedHeight n Θ₁ Θ₂ (b + sosMixedLiftTranslation K) =
            interfaceTiltedHeight n Θ₁ Θ₂ b + δ := by
          simpa [δ] using hshift
        rw [this]
        dsimp [N, B, m]
        push_cast
        linarith [hδhi, hbheight]
      refine ⟨b + sosMixedLiftTranslation K + (0, 0, -((m : ℤ))), ?_, ?_⟩
      · simpa [mul_neg, mul_one] using hcombined
      · simpa [htranslated] using
          (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N _).mpr hendheight
        
  | false =>
      have hbslab : TiltedIsing.InTopSlab n Θ₁ Θ₂ M b := by
        simpa [hcolor] using hend
      have hbheight : (M : ℝ) < interfaceTiltedHeight n Θ₁ Θ₂ b :=
        (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M b).mp hbslab
      let m : ℕ := 2 * B
      have hspin (j : ℕ) (hj : j ≤ m) :
          σ (b + (0, 0, (j : ℤ))) = false := by
        apply hσ.2.2
        apply (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ M _).mpr
        rw [interfaceTiltedHeight_vertical]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hspinRay (j : ℕ) (hj : j ≤ m) :
          sosMixedLiftTranslateConfiguration K σ
            (b + sosMixedLiftTranslation K + (0, 0, (j : ℤ))) =
          sosMixedLiftTranslateConfiguration K σ c := by
        rw [sosMixedLiftTranslateConfiguration_apply,
          sosMixedLiftTranslateConfiguration_apply]
        have hleft : (b + sosMixedLiftTranslation K + (0, 0, (j : ℤ))) -
            sosMixedLiftTranslation K = b + (0, 0, (j : ℤ)) := by
          ext <;> simp [sosMixedLiftTranslation, Prod.add_def, Prod.sub_def,
            sub_eq_add_neg] <;> ring
        have hright : c - sosMixedLiftTranslation K = c₀ := by
          simp [c₀, Prod.sub_def, sosMixedLiftTranslation, sub_eq_add_neg]
        rw [hleft, hright, hspin j hj]
        rw [hcolor]
      have htranslated :
          sosMixedLiftTranslateConfiguration K σ c = false := by
        simpa [sosMixedLiftTranslateConfiguration_apply, c₀] using hcolor
      let ray := sosMixedVerticalRayPathTo
        (sosMixedLiftTranslateConfiguration K σ)
        (b + sosMixedLiftTranslation K) c (1) (Or.inr rfl) m (by
          intro j hj
          simpa [mul_one] using hspinRay j hj)
      have hcombined := hpath.trans ray
      have hendheight : (N : ℝ) < interfaceTiltedHeight n Θ₁ Θ₂
          (b + sosMixedLiftTranslation K + (0, 0, (m : ℤ))) := by
        have hshift := sosMixedLiftTranslateHeight n Θ₁ Θ₂ K b
        rw [interfaceTiltedHeight_vertical]
        have : interfaceTiltedHeight n Θ₁ Θ₂ (b + sosMixedLiftTranslation K) =
            interfaceTiltedHeight n Θ₁ Θ₂ b + δ := by
          simpa [δ] using hshift
        rw [this]
        dsimp [N, B, m]
        push_cast
        linarith [hδlo, hbheight]
      refine ⟨b + sosMixedLiftTranslation K + (0, 0, (m : ℤ)), ?_, ?_⟩
      · simpa [mul_one] using hcombined
      · simpa [htranslated] using
          (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N _).mpr hendheight

/-- The column graph height moves with the same diagonal displacement. -/
theorem sosMixedLiftTranslateColumnHeight (K : ℤ) {σ : Cube → Bool}
    (hEnds : HasFiberEnds 2 σ) :
    TiltedIsing.columnHeight (sosMixedLiftTranslateConfiguration K σ) =
      fun x => TiltedIsing.columnHeight σ (x.1 - K, x.2 - K) + K := by
  funext x
  rw [← charge_column_eq_columnHeight (sosMixedLiftTranslateConfiguration K σ) x]
  change charge (fun z => fiber 2 σ (x.1 - K, x.2 - K, 0) (z - K)) = _
  rw [charge_shift (fiber 2 σ (x.1 - K, x.2 - K, 0))
    (hEnds (x.1 - K, x.2 - K, 0)) K]
  rw [charge_column_eq_columnHeight σ (x.1 - K, x.2 - K)]

/-- Diagonal translation preserves graph configurations on a carrier with vertical fiber ends. -/
theorem sosMixedLiftTranslate_graph (K : ℤ) {σ : Cube → Bool}
    (hEnds : HasFiberEnds 2 σ) (hgraph : IsGraphConfiguration σ) :
    IsGraphConfiguration (sosMixedLiftTranslateConfiguration K σ) := by
  intro x z
  rw [sosMixedLiftTranslateConfiguration_apply,
    sosMixedLiftTranslateColumnHeight K hEnds]
  change σ (x.1 - K, x.2 - K, z - K) =
    decide (z < TiltedIsing.columnHeight σ (x.1 - K, x.2 - K) + K)
  have h := hgraph (x.1 - K, x.2 - K) (z - K)
  change σ (x.1 - K, x.2 - K, z - K) =
    decide (z - K < TiltedIsing.columnHeight σ (x.1 - K, x.2 - K)) at h
  exact h.trans (Bool.decide_congr (by omega))

/-- Diagonal translation preserves the HMSOS predicate. -/
theorem sosMixedLiftTranslate_hmsos (K : ℤ) {σ : Cube → Bool}
    (hEnds : HasFiberEnds 2 σ) (hH : IsHMSOSSurface σ) :
    IsHMSOSSurface (sosMixedLiftTranslateConfiguration K σ) := by
  refine ⟨sosMixedLiftTranslate_graph K hEnds hH.1, ?_⟩
  intro x₁ x₂
  rw [sosMixedLiftTranslateColumnHeight K hEnds]
  change TiltedIsing.columnHeight σ (x₁ - K, x₂ + 1 - K) + K ≤
    TiltedIsing.columnHeight σ (x₁ - K, x₂ - K) + K
  have h := hH.2 (x₁ - K) (x₂ - K)
  have hcoord : x₂ + 1 - K = x₂ - K + 1 := by omega
  rw [hcoord]
  linarith

/-- Relabel one axis defect by the common diagonal lift displacement. Its support, finite-slab
carrier and bubble-free paths all move with its configuration. -/
def sosMixedTranslateAxisDefect {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (K : ℤ) (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ) := by
  classical
  refine ⟨sosMixedLiftTranslateConfiguration K d.configuration,
    sosMixedAxisSupportTranslate i K d.support, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, hM, hNB⟩ := d.periodicBubbleFree
    refine ⟨M + ⌈|((K : ℝ) *
      (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊,
      sosMixedLiftTranslate_mem_tiltedConfigs n Θ₁ Θ₂ M
        ⟨d.configuration, hM⟩ K, ?_⟩
    exact sosMixedLiftTranslate_bubbleFree n Θ₁ Θ₂ M K d.configuration hM hNB
  · have ⟨M, hM, _⟩ := d.periodicBubbleFree
    have hEnds := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M d.configuration hM i
    funext c
    have htranslate := tetris_translate i d.configuration hEnds
      (-sosMixedLiftTranslation K) c
    calc
      tetris i (sosMixedLiftTranslateConfiguration K d.configuration) c =
          tetris i d.configuration (c - sosMixedLiftTranslation K) := by
        change tetris i
          (fun x => d.configuration (x - sosMixedLiftTranslation K)) c = _
        simpa [sosMixedLiftTranslation, Prod.add_def, sub_eq_add_neg] using htranslate
      _ = sosMixedLiftTranslateConfiguration K φ c := by
        rw [sosMixedLiftTranslateConfiguration_apply]
        exact congrFun d.tetrisImage (c - sosMixedLiftTranslation K)
  · calc
      axisDefectSupport i (sosMixedLiftTranslateConfiguration K d.configuration)
          (sosMixedLiftTranslateConfiguration K φ) =
          sosMixedPlaneSupportTranslate i K (axisDefectSupport i d.configuration φ) :=
        axisDefectSupport_translate K d.configuration φ
      _ = axisSupportLift i (sosMixedAxisSupportTranslate i K d.support) := by
        rw [d.supportLiftEq, axisSupportLift_translate]
  · exact axisQuotientSqStarConnected_translate i K d.connected

/-- The inverse diagonal translation returns every defect configuration pointwise. -/
theorem sosMixedTranslateAxisDefect_configuration_inverse
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (K : ℤ) (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    sosMixedLiftTranslateConfiguration (-K)
      (sosMixedTranslateAxisDefect K d).configuration = d.configuration := by
  exact sosMixedLiftTranslateConfiguration_inverse K d.configuration

/-- The inverse diagonal translation returns every quotient defect support. -/
theorem sosMixedTranslateAxisDefect_support_inverse
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (K : ℤ) (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    sosMixedAxisSupportTranslate i (-K)
      (sosMixedTranslateAxisDefect K d).support = d.support := by
  change sosMixedAxisSupportTranslate i (-K)
      (sosMixedAxisSupportTranslate i K d.support) = d.support
  ext q
  rw [mem_sosMixedAxisSupportTranslate_iff, mem_sosMixedAxisSupportTranslate_iff]
  have hq : sosMixedAxisQuotientTranslate i (-K)
      (sosMixedAxisQuotientTranslate i K q) = q := by
    exact (sosMixedAxisQuotientTranslate_equiv i K).left_inv q
  simp only [Int.neg_neg]
  rw [hq]

theorem sosMixedTranslateAxisDefect_injective {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (K : ℤ) :
    Function.Injective
      (fun d : AxisTorusDefect n Θ₁ Θ₂ i φ => sosMixedTranslateAxisDefect K d) := by
  intro d e h
  have hconfig := congrArg AxisTorusDefect.configuration h
  have hconfig' := congrArg (sosMixedLiftTranslateConfiguration (-K)) hconfig
  rw [sosMixedTranslateAxisDefect_configuration_inverse K d,
    sosMixedTranslateAxisDefect_configuration_inverse K e] at hconfig'
  have hsupport := congrArg AxisTorusDefect.support h
  have hsupport' := congrArg (sosMixedAxisSupportTranslate i (-K)) hsupport
  rw [sosMixedTranslateAxisDefect_support_inverse K d,
    sosMixedTranslateAxisDefect_support_inverse K e] at hsupport'
  cases d with
  | mk dc ds dp dt dsl dconn =>
    cases e with
    | mk ec es ep et esl econn =>
      simp_all only [hconfig', hsupport']

noncomputable def sosMixedTranslateAxisDefectEmbedding {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ : Cube → Bool} (K : ℤ) :
    AxisTorusDefect n Θ₁ Θ₂ i φ ↪
      AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ) :=
  ⟨sosMixedTranslateAxisDefect K, sosMixedTranslateAxisDefect_injective K⟩

/-- Translation of an unordered defect family, preserving its finite multiplicity-free carrier. -/
noncomputable def sosMixedTranslateAxisDefectFamily {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ)) :=
  D.map (sosMixedTranslateAxisDefectEmbedding K)

theorem sosMixedTranslateAxisDefectFamily_supportsNonempty
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hne : ∀ d ∈ D, d.support.Nonempty) :
    ∀ d ∈ sosMixedTranslateAxisDefectFamily K D, d.support.Nonempty := by
  intro d hd
  rcases Finset.mem_map.mp hd with ⟨e, he, rfl⟩
  rcases hne e he with ⟨q, hq⟩
  exact ⟨sosMixedAxisQuotientTranslate i K q, ⟨q, hq, rfl⟩⟩

theorem sosMixedTranslateAxisDefectFamily_separated
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) :
    AxisDefectFamilySeparated (sosMixedTranslateAxisDefectFamily K D) := by
  intro a ha b hb hab q hq r hr
  rcases Finset.mem_map.mp ha with ⟨d, hd, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨e, he, rfl⟩
  have hne : d ≠ e := by
    intro hde
    apply hab
    simpa [hde]
  have hq' := (mem_sosMixedAxisSupportTranslate_iff i K d.support q).mp hq
  have hr' := (mem_sosMixedAxisSupportTranslate_iff i K e.support r).mp hr
  intro hor
  apply (hD d hd e he hne _ hq' _ hr')
  cases hor with
  | inl hqr => exact Or.inl (congrArg (sosMixedAxisQuotientTranslate i (-K)) hqr)
  | inr hadj => exact Or.inr (axisQuotientSqStarAdj_translate i (-K) hadj)

theorem combineAxisDefectFamily_eq_configuration_of_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D)
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (hd : d ∈ D)
    (c : Cube) (hq : (QuotientAddGroup.mk (axisPlanePoint i c) :
      AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD c = d.configuration c := by
  classical
  unfold combineAxisDefectFamily
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  have hq' : q ∈ d.support := hq
  have hex : ∃ e, e ∈ D ∧ q ∈ e.support := ⟨d, hd, hq'⟩
  have hUnique : ∃! e, e ∈ D ∧ q ∈ e.support := by
    refine ⟨d, ⟨hd, hq'⟩, ?_⟩
    intro e he
    by_contra hne
    exact (hD d hd e he.1 (Ne.symm hne) q hq' q he.2) (Or.inl rfl)
  have hchosen : Classical.choose hUnique = d := by
    exact hUnique.choose_eq_iff.mpr ⟨hd, hq'⟩
  rw [dif_pos (by simpa [q] using hex)]
  change (Classical.choose hUnique).configuration c = d.configuration c
  rw [hchosen]

theorem combineAxisDefectFamily_eq_reference_of_no_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D)
    (c : Cube)
    (hq : ∀ d ∈ D,
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∉ d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD c = φ c := by
  classical
  unfold combineAxisDefectFamily
  by_cases h : ∃ d, d ∈ D ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
  · rcases h with ⟨d, hd, hqd⟩
    exact (hq d hd hqd).elim
  · simp [h]

theorem sosMixedTranslateCombineAxisDefectFamily
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) :
    sosMixedLiftTranslateConfiguration K
      (combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD) =
    combineAxisDefectFamily n Θ₁ Θ₂ i
      (sosMixedLiftTranslateConfiguration K φ)
      (sosMixedTranslateAxisDefectFamily K D)
      (sosMixedTranslateAxisDefectFamily_separated K D hD) := by
  funext c
  let c₀ := c - sosMixedLiftTranslation K
  let q₀ : AxisSquareTorus n Θ₁ Θ₂ i :=
    QuotientAddGroup.mk (axisPlanePoint i c₀)
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  have hc : c₀ + sosMixedLiftTranslation K = c := by
    ext <;> simp [c₀, sosMixedLiftTranslation, Prod.add_def,
      Prod.sub_def, sub_eq_add_neg]
  have hq : sosMixedAxisQuotientTranslate i K q₀ = q := by
    have hplane := axisPlanePoint_add_diagonal i K c₀
    rw [hc] at hplane
    change sosMixedAxisQuotientTranslate i K
        (QuotientAddGroup.mk (axisPlanePoint i c₀)) =
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i)
    rw [sosMixedAxisQuotientTranslate]
    change (QuotientAddGroup.mk (axisPlanePoint i c₀) : AxisSquareTorus n Θ₁ Θ₂ i) +
        QuotientAddGroup.mk (sosMixedAxisPlaneShift i K) = _
    rw [← QuotientAddGroup.mk_add, hplane]
  have hqback : sosMixedAxisQuotientTranslate i (-K) q = q₀ := by
    calc
      sosMixedAxisQuotientTranslate i (-K) q =
          sosMixedAxisQuotientTranslate i (-K)
            (sosMixedAxisQuotientTranslate i K q₀) := congrArg _ hq.symm
      _ = q₀ := (sosMixedAxisQuotientTranslate_equiv i K).left_inv q₀
  by_cases hsel : ∃ d ∈ D, q₀ ∈ d.support
  · rcases hsel with ⟨d, hd, hqd⟩
    have hqtranslated : q ∈ (sosMixedTranslateAxisDefect K d).support := by
      change q ∈ sosMixedAxisSupportTranslate i K d.support
      rw [mem_sosMixedAxisSupportTranslate_iff]
      rw [hqback]
      exact hqd
    have hdin : sosMixedTranslateAxisDefect K d ∈
        sosMixedTranslateAxisDefectFamily K D :=
      Finset.mem_map.mpr ⟨d, hd, rfl⟩
    rw [sosMixedLiftTranslateConfiguration_apply]
    rw [combineAxisDefectFamily_eq_configuration_of_support
      D hD d hd c₀ hqd]
    rw [combineAxisDefectFamily_eq_configuration_of_support
      (sosMixedTranslateAxisDefectFamily K D)
      (sosMixedTranslateAxisDefectFamily_separated K D hD)
      (sosMixedTranslateAxisDefect K d) hdin c hqtranslated]
    rfl
  · have hqnone : ∀ d ∈ sosMixedTranslateAxisDefectFamily K D, q ∉ d.support := by
      intro d' hd' hq'
      rcases Finset.mem_map.mp hd' with ⟨d, hd, rfl⟩
      have hq0' := (mem_sosMixedAxisSupportTranslate_iff i K d.support q).mp hq'
      apply hsel
      exact ⟨d, hd, hqback.symm ▸ hq0'⟩
    have hq₀none : ∀ d ∈ D, q₀ ∉ d.support := by
      intro d hd hq'
      exact hsel ⟨d, hd, hq'⟩
    rw [sosMixedLiftTranslateConfiguration_apply]
    rw [combineAxisDefectFamily_eq_reference_of_no_support D hD c₀
      (by simpa [q₀] using hq₀none)]
    rw [combineAxisDefectFamily_eq_reference_of_no_support
      (sosMixedTranslateAxisDefectFamily K D)
      (sosMixedTranslateAxisDefectFamily_separated K D hD) c hqnone]
    rfl

/-- Tetris sorting commutes with the diagonal relabelling on a fiber-ended configuration. -/
theorem sosMixedLiftTranslate_tetris {i : Fin 3} (K : ℤ) (σ : Cube → Bool)
    (hEnds : HasFiberEnds i σ) :
    tetris i (sosMixedLiftTranslateConfiguration K σ) =
      sosMixedLiftTranslateConfiguration K (tetris i σ) := by
  funext c
  have ht := tetris_translate i σ hEnds (-sosMixedLiftTranslation K) c
  change tetris i (fun x => σ (x - sosMixedLiftTranslation K)) c = _
  rw [sosMixedLiftTranslateConfiguration_apply]
  simpa [sosMixedLiftTranslation, Prod.add_def, sub_eq_add_neg] using ht

/-- The diagonal action on a complete two-step history over the translated reference. -/
noncomputable def sosMixedTranslateHistory {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ) := by
  classical
  let M₁ := Classical.choose h.intermediatePeriodic
  have hM₁ := Classical.choose_spec h.intermediatePeriodic
  let M₂ := Classical.choose h.finalPeriodic
  have hM₂ := Classical.choose_spec h.finalPeriodic
  let hEnds₁₀ : HasFiberEnds 0 h.intermediate :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M₁ h.intermediate hM₁ 0
  let hEnds₁₂ : HasFiberEnds 2 h.intermediate :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M₁ h.intermediate hM₁ 2
  let hEnds₂ : HasFiberEnds 1 h.finalSurface :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M₂ h.finalSurface hM₂ 1
  refine ⟨sosMixedTranslateAxisDefectFamily K h.outerDefects,
    sosMixedTranslateAxisDefectFamily_supportsNonempty K h.outerDefects
      h.outerSupportsNonempty,
    sosMixedTranslateAxisDefectFamily_separated K h.outerDefects h.outerSeparated,
    sosMixedLiftTranslateConfiguration K h.intermediate,
    ?_, sosMixedLiftTranslate_hmsos K hEnds₁₂ h.intermediateHmsos, ?_, ?_,
    sosMixedTranslateAxisDefectFamily K h.innerDefects,
    sosMixedTranslateAxisDefectFamily_supportsNonempty K h.innerDefects
      h.innerSupportsNonempty,
    sosMixedTranslateAxisDefectFamily_separated K h.innerDefects h.innerSeparated,
    sosMixedLiftTranslateConfiguration K h.finalSurface, ?_,
    sosMixedLiftTranslate_antitone K h.finalSos, ?_, ?_⟩
  · exact ⟨M₁ + ⌈|((K : ℝ) *
      (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊,
      sosMixedLiftTranslate_mem_tiltedConfigs n Θ₁ Θ₂ M₁
        ⟨h.intermediate, hM₁⟩ K⟩
  · rw [h.intermediateIsPatch]
    exact sosMixedTranslateCombineAxisDefectFamily K h.outerDefects h.outerSeparated
  · calc
      tetris 0 (sosMixedLiftTranslateConfiguration K h.intermediate) =
          sosMixedLiftTranslateConfiguration K (tetris 0 h.intermediate) :=
        sosMixedLiftTranslate_tetris K h.intermediate hEnds₁₀
      _ = sosMixedLiftTranslateConfiguration K φ.1 := congrArg
        (sosMixedLiftTranslateConfiguration K) h.outerTetris
      _ = (sosMixedLiftTranslateReference K φ).1 := rfl
  · exact ⟨M₂ + ⌈|((K : ℝ) *
      (1 + ((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)))|⌉₊,
      sosMixedLiftTranslate_mem_tiltedConfigs n Θ₁ Θ₂ M₂
        ⟨h.finalSurface, hM₂⟩ K⟩
  · rw [h.finalIsPatch]
    exact sosMixedTranslateCombineAxisDefectFamily K h.innerDefects h.innerSeparated
  · calc
      tetris 1 (sosMixedLiftTranslateConfiguration K h.finalSurface) =
          sosMixedLiftTranslateConfiguration K (tetris 1 h.finalSurface) :=
        sosMixedLiftTranslate_tetris K h.finalSurface hEnds₂
      _ = sosMixedLiftTranslateConfiguration K h.intermediate :=
        congrArg (sosMixedLiftTranslateConfiguration K) h.innerTetris

/-- The inverse action returns the intermediate configuration of a history. -/
theorem sosMixedTranslateHistory_intermediate_inverse {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosMixedLiftTranslateConfiguration (-K)
      (sosMixedTranslateHistory K h).intermediate = h.intermediate :=
  by
    change sosMixedLiftTranslateConfiguration (-K)
      (sosMixedLiftTranslateConfiguration K h.intermediate) = h.intermediate
    exact sosMixedLiftTranslateConfiguration_inverse K h.intermediate

/-- The inverse action returns the final configuration of a history. -/
theorem sosMixedTranslateHistory_final_inverse {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosMixedLiftTranslateConfiguration (-K)
      (sosMixedTranslateHistory K h).finalSurface = h.finalSurface :=
  by
    change sosMixedLiftTranslateConfiguration (-K)
      (sosMixedLiftTranslateConfiguration K h.finalSurface) = h.finalSurface
    exact sosMixedLiftTranslateConfiguration_inverse K h.finalSurface

private theorem sosMixedPeriod_add {n Θ₁ Θ₂ : ℕ+} {v w : Cube}
    (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v)
    (hw : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ w) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (v + w) := by
  rcases hv with ⟨a, b, rfl⟩
  rcases hw with ⟨c, d, rfl⟩
  refine ⟨a + c, b + d, ?_⟩
  ext <;> simp [mul_add] <;> ring

private theorem sosMixedPeriod_neg {n Θ₁ Θ₂ : ℕ+} {v : Cube}
    (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (-v) := by
  rcases hv with ⟨a, b, rfl⟩
  refine ⟨-a, -b, ?_⟩
  ext <;> simp [mul_neg] <;> ring

private theorem sosMixedPeriod_sub {n Θ₁ Θ₂ : ℕ+} {v w : Cube}
    (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v)
    (hw : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ w) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (v - w) := by
  have := sosMixedPeriod_add hv (sosMixedPeriod_neg hw)
  simpa [sub_eq_add_neg] using this

noncomputable def sosMixedNormalizeCube (n Θ₁ Θ₂ : ℕ+) (c : Cube) : Cube :=
  Classical.choose (TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ c)

theorem sosMixedNormalizeCube_spec (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂
        (sosMixedNormalizeCube n Θ₁ Θ₂ c - c) ∧
      0 ≤ (sosMixedNormalizeCube n Θ₁ Θ₂ c).1 ∧
      (sosMixedNormalizeCube n Θ₁ Θ₂ c).1 < ((n : ℕ) : ℤ) ∧
      0 ≤ (sosMixedNormalizeCube n Θ₁ Θ₂ c).2.1 ∧
      (sosMixedNormalizeCube n Θ₁ Θ₂ c).2.1 < ((n : ℕ) : ℤ) :=
  Classical.choose_spec (TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ c)

private theorem sosMixedFundamentalCube_eq_of_period {n Θ₁ Θ₂ : ℕ+}
    {c d : Cube}
    (hc : 0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ))
    (hd : 0 ≤ d.1 ∧ d.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ d.2.1 ∧ d.2.1 < ((n : ℕ) : ℤ))
    (hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (c - d)) : c = d := by
  rcases hperiod with ⟨a, b, hab⟩
  have hx : c.1 - d.1 = a * ((n : ℕ) : ℤ) := by
    have := congrArg Prod.fst hab
    simpa using this
  have hy : c.2.1 - d.2.1 = b * ((n : ℕ) : ℤ) := by
    have := congrArg (fun x : Cube => x.2.1) hab
    simpa using this
  have hn : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  have hdivx : ((n : ℕ) : ℤ) ∣ c.1 - d.1 := by
    refine ⟨a, ?_⟩
    rw [hx]
    ring
  have hdivy : ((n : ℕ) : ℤ) ∣ c.2.1 - d.2.1 := by
    refine ⟨b, ?_⟩
    rw [hy]
    ring
  have hdx : c.1 - d.1 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdivx
    by_cases hnon : 0 ≤ c.1 - d.1
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnon (by omega)
    · have hnon' : 0 ≤ d.1 - c.1 := by omega
      have hlt : d.1 - c.1 < ((n : ℕ) : ℤ) := by omega
      have hneg : c.1 - d.1 = -(d.1 - c.1) := by ring
      rw [hneg, Int.natAbs_neg]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnon' hlt
  have hdy : c.2.1 - d.2.1 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdivy
    by_cases hnon : 0 ≤ c.2.1 - d.2.1
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnon (by omega)
    · have hnon' : 0 ≤ d.2.1 - c.2.1 := by omega
      have hlt : d.2.1 - c.2.1 < ((n : ℕ) : ℤ) := by omega
      have hneg : c.2.1 - d.2.1 = -(d.2.1 - c.2.1) := by ring
      rw [hneg, Int.natAbs_neg]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnon' hlt
  have ha : a = 0 := by
    have hmul : a * ((n : ℕ) : ℤ) = 0 := by rw [← hx, hdx]
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact (ne_of_gt hn h).elim
  have hb : b = 0 := by
    have hmul : b * ((n : ℕ) : ℤ) = 0 := by rw [← hy, hdy]
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact (ne_of_gt hn h).elim
  have hz : c.2.2 - d.2.2 = 0 := by
    have h := congrArg (fun x : Cube => x.2.2) hab
    simp [ha, hb] at h
    exact h
  apply Prod.ext
  · exact sub_eq_zero.mp hdx
  · apply Prod.ext
    · exact sub_eq_zero.mp hdy
    · exact sub_eq_zero.mp hz

private theorem sosMixedNormalizeCube_eq_of_period {n Θ₁ Θ₂ : ℕ+}
    {c d : Cube} (hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (c - d)) :
    sosMixedNormalizeCube n Θ₁ Θ₂ c = sosMixedNormalizeCube n Θ₁ Θ₂ d := by
  have hc := sosMixedNormalizeCube_spec n Θ₁ Θ₂ c
  have hd := sosMixedNormalizeCube_spec n Θ₁ Θ₂ d
  have hperiod' := sosMixedPeriod_sub (sosMixedPeriod_add hc.1 hperiod) hd.1
  have hcoord : (sosMixedNormalizeCube n Θ₁ Θ₂ c -
      sosMixedNormalizeCube n Θ₁ Θ₂ d) =
      (sosMixedNormalizeCube n Θ₁ Θ₂ c - c) + (c - d) -
        (sosMixedNormalizeCube n Θ₁ Θ₂ d - d) := by abel
  rw [← hcoord] at hperiod'
  exact sosMixedFundamentalCube_eq_of_period
    ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
    ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩ hperiod'

private def sosMixedFundamentalCell (n : ℕ+) (c : Cube) : Prop :=
  0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ)

private theorem sosMixedNormalizeCube_eq_self_of_fundamental
    {n Θ₁ Θ₂ : ℕ+} {c : Cube}
    (hc : sosMixedFundamentalCell n c) :
    sosMixedNormalizeCube n Θ₁ Θ₂ c = c := by
  exact sosMixedFundamentalCube_eq_of_period
    (sosMixedNormalizeCube_spec n Θ₁ Θ₂ c).2 hc
    (sosMixedNormalizeCube_spec n Θ₁ Θ₂ c).1

private def sosMixedTranslateCellBond {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (b : Cube × Fin 3) : Cube × Fin 3 :=
  (sosMixedNormalizeCube n Θ₁ Θ₂ (b.1 + sosMixedLiftTranslation K), b.2)

private theorem sosMixedNormalizeShift_period {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (c : Cube) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (sosMixedNormalizeCube n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) -
        sosMixedLiftTranslation K - c) := by
  have h := (sosMixedNormalizeCube_spec n Θ₁ Θ₂
    (c + sosMixedLiftTranslation K)).1
  convert h using 1 <;> abel

private theorem sosMixedTranslateSpin_normalized {n Θ₁ Θ₂ : ℕ+}
    (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (K : ℤ) (c : Cube) :
    sosMixedLiftTranslateConfiguration K σ
      (sosMixedNormalizeCube n Θ₁ Θ₂ (c + sosMixedLiftTranslation K)) = σ c := by
  rw [sosMixedLiftTranslateConfiguration_apply]
  exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ
    (sosMixedNormalizeShift_period K c)).symm

private theorem sosMixedTranslateSpin_normalized_step {n Θ₁ Θ₂ : ℕ+}
    (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (K : ℤ) (c : Cube) (i : Fin 3) :
    sosMixedLiftTranslateConfiguration K σ
      (sosMixedNormalizeCube n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) +
        TiltedIsing.unitVec i) = σ (c + TiltedIsing.unitVec i) := by
  rw [sosMixedLiftTranslateConfiguration_apply]
  have hperiod := sosMixedNormalizeShift_period (n := n) (Θ₁ := Θ₁)
    (Θ₂ := Θ₂) K c
  have hcoord :
      (sosMixedNormalizeCube n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) +
        TiltedIsing.unitVec i - sosMixedLiftTranslation K) -
          (c + TiltedIsing.unitVec i) =
        sosMixedNormalizeCube n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) -
          sosMixedLiftTranslation K - c := by abel
  have hperiod' : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      ((sosMixedNormalizeCube n Θ₁ Θ₂ (c + sosMixedLiftTranslation K) +
        TiltedIsing.unitVec i - sosMixedLiftTranslation K) -
          (c + TiltedIsing.unitVec i)) := by
    rw [hcoord]
    exact hperiod
  exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ hperiod').symm

/-- Diagonal lift translation preserves the frozen finite-cell Ising energy. The proof
reindexes disagreement bonds by their unique representatives in the same tilted period cell. -/
theorem sosMixedLiftTranslate_isingEnergy {n Θ₁ Θ₂ : ℕ+}
    (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (K : ℤ) :
    TiltedIsing.isingEnergy n (sosMixedLiftTranslateConfiguration K σ) =
      TiltedIsing.isingEnergy n σ := by
  let f : Cube × Fin 3 → Cube × Fin 3 :=
    sosMixedTranslateCellBond (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K
  have hforward (b : Cube × Fin 3) (hb : b ∈ interfaceCellBonds n σ) :
      f b ∈ interfaceCellBonds n (sosMixedLiftTranslateConfiguration K σ) := by
    simp only [interfaceCellBonds, Set.mem_setOf_eq] at hb
    have hcell : sosMixedFundamentalCell n b.1 := by
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    have hdis : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) := by
      exact hb.2.2.2.2
    simp only [interfaceCellBonds, Set.mem_setOf_eq]
    dsimp [f, sosMixedTranslateCellBond]
    refine ⟨(sosMixedNormalizeCube_spec n Θ₁ Θ₂
      (b.1 + sosMixedLiftTranslation K)).2.1,
      (sosMixedNormalizeCube_spec n Θ₁ Θ₂
        (b.1 + sosMixedLiftTranslation K)).2.2.1,
      (sosMixedNormalizeCube_spec n Θ₁ Θ₂
        (b.1 + sosMixedLiftTranslation K)).2.2.2.1,
      (sosMixedNormalizeCube_spec n Θ₁ Θ₂
        (b.1 + sosMixedLiftTranslation K)).2.2.2.2, ?_⟩
    have hleft := sosMixedTranslateSpin_normalized M σ hσ K b.1
    have hright := sosMixedTranslateSpin_normalized_step M σ hσ K b.1 b.2
    change sosMixedLiftTranslateConfiguration K σ
        (sosMixedNormalizeCube n Θ₁ Θ₂
          (b.1 + sosMixedLiftTranslation K)) ≠
      sosMixedLiftTranslateConfiguration K σ
        (sosMixedNormalizeCube n Θ₁ Θ₂
          (b.1 + sosMixedLiftTranslation K) + TiltedIsing.unitVec b.2)
    rw [hleft, hright]
    exact hdis
  have hreverse (b : Cube × Fin 3)
      (hb : b ∈ interfaceCellBonds n (sosMixedLiftTranslateConfiguration K σ)) :
      ∃ a ∈ interfaceCellBonds n σ, f a = b := by
    simp only [interfaceCellBonds, Set.mem_setOf_eq] at hb
    let a : Cube × Fin 3 :=
      (sosMixedNormalizeCube n Θ₁ Θ₂ (b.1 - sosMixedLiftTranslation K), b.2)
    have hacell : sosMixedFundamentalCell n a.1 := by
      exact ⟨(sosMixedNormalizeCube_spec n Θ₁ Θ₂
          (b.1 - sosMixedLiftTranslation K)).2.1,
        (sosMixedNormalizeCube_spec n Θ₁ Θ₂
          (b.1 - sosMixedLiftTranslation K)).2.2.1,
        (sosMixedNormalizeCube_spec n Θ₁ Θ₂
          (b.1 - sosMixedLiftTranslation K)).2.2.2.1,
        (sosMixedNormalizeCube_spec n Θ₁ Θ₂
          (b.1 - sosMixedLiftTranslation K)).2.2.2.2⟩
    have hperioda : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
        (a.1 + sosMixedLiftTranslation K - b.1) := by
      have h := (sosMixedNormalizeCube_spec n Θ₁ Θ₂
        (b.1 - sosMixedLiftTranslation K)).1
      convert h using 1 <;> dsimp [a] <;> abel
    have hnormEq : f a = b := by
      apply Prod.ext
      · change sosMixedNormalizeCube n Θ₁ Θ₂
          (a.1 + sosMixedLiftTranslation K) = b.1
        rw [sosMixedNormalizeCube_eq_of_period hperioda]
        have hbcell : sosMixedFundamentalCell n b.1 :=
          ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
        exact sosMixedNormalizeCube_eq_self_of_fundamental hbcell
      · rfl
    have hdisA : σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) := by
      have hperiodLeft : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
          (a.1 - (b.1 - sosMixedLiftTranslation K)) := by
        convert hperioda using 1 <;> abel
      have hleft := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ
        (c := b.1 - sosMixedLiftTranslation K) (d := a.1) hperiodLeft
      have hcoord : (a.1 + TiltedIsing.unitVec a.2) -
          (b.1 - sosMixedLiftTranslation K + TiltedIsing.unitVec b.2) =
          a.1 + sosMixedLiftTranslation K - b.1 := by
        simp [a]
        abel
      have hrightPeriod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
          ((a.1 + TiltedIsing.unitVec a.2) -
            (b.1 - sosMixedLiftTranslation K + TiltedIsing.unitVec b.2)) := by
        rw [hcoord]
        exact hperioda
      have hright := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ
        (c := b.1 - sosMixedLiftTranslation K + TiltedIsing.unitVec b.2)
        (d := a.1 + TiltedIsing.unitVec a.2) hrightPeriod
      intro heq
      apply hb.2.2.2.2
      calc
        sosMixedLiftTranslateConfiguration K σ b.1 =
            σ (b.1 - sosMixedLiftTranslation K) :=
          sosMixedLiftTranslateConfiguration_apply K σ b.1
        _ = σ a.1 := hleft
        _ = σ (a.1 + TiltedIsing.unitVec a.2) := heq
        _ = σ (b.1 - sosMixedLiftTranslation K + TiltedIsing.unitVec b.2) :=
          hright.symm
        _ = σ (b.1 + TiltedIsing.unitVec b.2 - sosMixedLiftTranslation K) := by
          congr 1
          abel
        _ = sosMixedLiftTranslateConfiguration K σ
            (b.1 + TiltedIsing.unitVec b.2) := by
          symm
          exact sosMixedLiftTranslateConfiguration_apply K σ
            (b.1 + TiltedIsing.unitVec b.2)
    have hamem : a ∈ interfaceCellBonds n σ := by
      simp only [interfaceCellBonds, Set.mem_setOf_eq]
      exact ⟨hacell.1, hacell.2.1, hacell.2.2.1, hacell.2.2.2, hdisA⟩
    refine ⟨a, hamem, hnormEq⟩
  have himage : f '' interfaceCellBonds n σ =
      interfaceCellBonds n (sosMixedLiftTranslateConfiguration K σ) := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hforward a ha
    · intro hb
      obtain ⟨a, ha, hfa⟩ := hreverse b hb
      exact ⟨a, ha, hfa⟩
  have hinj : Set.InjOn f (interfaceCellBonds n σ) := by
    intro a ha b hb hfab
    simp only [interfaceCellBonds, Set.mem_setOf_eq] at ha hb
    have hcellA : sosMixedFundamentalCell n a.1 := by
      exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
    have hcellB : sosMixedFundamentalCell n b.1 := by
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    have hnorm : sosMixedNormalizeCube n Θ₁ Θ₂
        (a.1 + sosMixedLiftTranslation K) =
      sosMixedNormalizeCube n Θ₁ Θ₂ (b.1 + sosMixedLiftTranslation K) := by
        exact congrArg Prod.fst hfab
    have hpA := (sosMixedNormalizeCube_spec n Θ₁ Θ₂
      (a.1 + sosMixedLiftTranslation K)).1
    have hpB := (sosMixedNormalizeCube_spec n Θ₁ Θ₂
      (b.1 + sosMixedLiftTranslation K)).1
    have hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a.1 - b.1) := by
      have hp := sosMixedPeriod_sub hpB hpA
      have hcoord : a.1 - b.1 =
          (sosMixedNormalizeCube n Θ₁ Θ₂ (b.1 + sosMixedLiftTranslation K) -
            (b.1 + sosMixedLiftTranslation K)) -
          (sosMixedNormalizeCube n Θ₁ Θ₂ (a.1 + sosMixedLiftTranslation K) -
            (a.1 + sosMixedLiftTranslation K)) := by
        rw [hnorm]
        abel
      rw [hcoord]
      exact hp
    have hbase := sosMixedFundamentalCube_eq_of_period hcellA hcellB hperiod
    apply Prod.ext
    · exact hbase
    · simpa [f, sosMixedTranslateCellBond] using congrArg Prod.snd hfab
  rw [← TiltedIsing.Impl.Interface.interfaceCellBonds_ncard n
      (sosMixedLiftTranslateConfiguration K σ),
    ← TiltedIsing.Impl.Interface.interfaceCellBonds_ncard n σ]
  rw [← himage]
  exact hinj.ncard_image

/-- Translating a two-step history preserves its total retained excess. -/
theorem sosMixedTranslateHistory_excess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosMixedTranslateHistory K h).excess = h.excess := by
  obtain ⟨Mφ, hMφ⟩ := φ.property
  obtain ⟨M₁, hM₁⟩ := h.intermediatePeriodic
  obtain ⟨M₂, hM₂⟩ := h.finalPeriodic
  simp only [twoStepHistory.excess]
  have hI : (sosMixedTranslateHistory K h).intermediate =
      sosMixedLiftTranslateConfiguration K h.intermediate := rfl
  have hF : (sosMixedTranslateHistory K h).finalSurface =
      sosMixedLiftTranslateConfiguration K h.finalSurface := rfl
  have hR : (sosMixedLiftTranslateReference K φ).1 =
      sosMixedLiftTranslateConfiguration K φ.1 := rfl
  rw [hI, hF, hR]
  rw [sosMixedLiftTranslate_isingEnergy M₁ h.intermediate hM₁ K,
    sosMixedLiftTranslate_isingEnergy Mφ φ.1 hMφ K,
    sosMixedLiftTranslate_isingEnergy M₂ h.finalSurface hM₂ K]

/-- The diagonal displacement vanishes under the projection used by lozenge tiles. -/
theorem sosMixedLiftTranslation_diagProj (K : ℤ) :
    diagProj (sosMixedLiftTranslation K) = (0, 0) := by
  ext <;> simp [diagProj, sosMixedLiftTranslation]

/-- Projected plaquettes do not move under the common diagonal lift displacement. -/
theorem sosMixedLiftTranslate_plaquetteEdge (K : ℤ) (c : Cube) (i : Fin 3) :
    plaquetteEdge (c + sosMixedLiftTranslation K) i = plaquetteEdge c i := by
  have h := TiltedIsing.Impl.Lozenge.plaquetteEdge_translate c
    (sosMixedLiftTranslation K) i
  rw [sosMixedLiftTranslation_diagProj] at h
  have hzero : translatedEdge (0, 0) (plaquetteEdge c i) = plaquetteEdge c i := by
    ext <;> simp [translatedEdge, translateHex, Prod.add_def]
  exact h.trans hzero

/-- The diagonal action preserves the set of projected surface plaquettes. -/
theorem sosMixedLiftTranslate_surfacePlaquetteImage (K : ℤ) (σ : Cube → Bool) :
    surfacePlaquetteImage (sosMixedLiftTranslateConfiguration K σ) =
      surfacePlaquetteImage σ := by
  ext e
  change e ∈ Set.range
      (surfacePlaquetteEdge (sosMixedLiftTranslateConfiguration K σ)) ↔
    e ∈ Set.range (surfacePlaquetteEdge σ)
  constructor
  · rintro ⟨⟨⟨c, i⟩, hc⟩, he⟩
    refine ⟨⟨(c - sosMixedLiftTranslation K, i), ?_⟩, ?_⟩
    · constructor
      · simpa [sosMixedLiftTranslateConfiguration_apply] using hc.1
      · have hcoord : c + TiltedIsing.unitVec i - sosMixedLiftTranslation K =
            (c - sosMixedLiftTranslation K) + TiltedIsing.unitVec i := by abel
        simpa [sosMixedLiftTranslateConfiguration_apply, hcoord] using hc.2
    · have hedge : plaquetteEdge
          (c - sosMixedLiftTranslation K) i = plaquetteEdge c i := by
        have h := TiltedIsing.Impl.Lozenge.plaquetteEdge_translate
          (c - sosMixedLiftTranslation K) (sosMixedLiftTranslation K) i
        rw [sosMixedLiftTranslation_diagProj] at h
        have hzero : translatedEdge (0, 0)
            (plaquetteEdge (c - sosMixedLiftTranslation K) i) =
              plaquetteEdge (c - sosMixedLiftTranslation K) i := by
          ext <;> simp [translatedEdge, translateHex, Prod.add_def]
        have h' : plaquetteEdge c i = translatedEdge (0, 0)
            (plaquetteEdge (c - sosMixedLiftTranslation K) i) := by
          simpa [sub_add_cancel, translatedEdge] using h
        exact hzero.symm.trans h'.symm
      simpa [surfacePlaquetteEdge, hedge] using he
  · rintro ⟨⟨⟨c, i⟩, hc⟩, he⟩
    refine ⟨⟨(c + sosMixedLiftTranslation K, i), ?_⟩, ?_⟩
    · constructor
      · simpa [sosMixedLiftTranslateConfiguration_apply] using hc.1
      · have hcoord : c + sosMixedLiftTranslation K + TiltedIsing.unitVec i -
            sosMixedLiftTranslation K = c + TiltedIsing.unitVec i := by abel
        simpa [sosMixedLiftTranslateConfiguration_apply, hcoord] using hc.2
    · have hedge := sosMixedLiftTranslate_plaquetteEdge K c i
      simpa [surfacePlaquetteEdge, hedge] using he

/-- Translate an oriented physical face while keeping its occupied-side label. -/
def sosMixedTranslateOrientedFace (K : ℤ)
    (q : TiltedIsing.Impl.Interface.OrientedReferenceFace) :
    TiltedIsing.Impl.Interface.OrientedReferenceFace :=
  ( (q.1.1 + sosMixedLiftTranslation K, q.1.2), q.2)

/-- The oriented reference-face set moves by the same diagonal displacement as the
configuration action. -/
theorem sosMixedLiftTranslate_orientedReferenceFaces (K : ℤ) (σ : Cube → Bool) :
    sosMixedTranslateOrientedFace K ''
        TiltedIsing.Impl.Interface.orientedReferenceFaces σ =
      TiltedIsing.Impl.Interface.orientedReferenceFaces
        (sosMixedLiftTranslateConfiguration K σ) := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases r with ⟨⟨c, i⟩, b⟩
    rcases hr with ⟨hpla, hspin⟩
    refine ⟨?_, ?_⟩
    · change (sosMixedLiftTranslateConfiguration K σ)
          (c + sosMixedLiftTranslation K) ≠
        (sosMixedLiftTranslateConfiguration K σ)
          (c + sosMixedLiftTranslation K + TiltedIsing.unitVec i)
      rw [sosMixedLiftTranslateConfiguration_apply,
        sosMixedLiftTranslateConfiguration_apply]
      have hbase : c + sosMixedLiftTranslation K - sosMixedLiftTranslation K = c := by abel
      have htop : c + sosMixedLiftTranslation K + TiltedIsing.unitVec i -
          sosMixedLiftTranslation K = c + TiltedIsing.unitVec i := by abel
      rw [hbase, htop]
      exact hpla
    · change (sosMixedLiftTranslateConfiguration K σ)
        (c + sosMixedLiftTranslation K) = b
      rw [sosMixedLiftTranslateConfiguration_apply]
      have hbase : c + sosMixedLiftTranslation K - sosMixedLiftTranslation K = c := by abel
      rw [hbase]
      exact hspin
  · intro hq
    rcases q with ⟨⟨c, i⟩, b⟩
    change IsReferencePlaquette (sosMixedLiftTranslateConfiguration K σ) (c, i) ∧
      (sosMixedLiftTranslateConfiguration K σ) c = b at hq
    change (sosMixedLiftTranslateConfiguration K σ) c ≠
        (sosMixedLiftTranslateConfiguration K σ) (c + TiltedIsing.unitVec i) ∧
      (sosMixedLiftTranslateConfiguration K σ) c = b at hq
    refine ⟨((c - sosMixedLiftTranslation K, i), b), ?_, ?_⟩
    · change IsReferencePlaquette σ
        (c - sosMixedLiftTranslation K, i) ∧
        σ (c - sosMixedLiftTranslation K) = b
      refine ⟨?_, ?_⟩
      · change σ (c - sosMixedLiftTranslation K) ≠
          σ (c - sosMixedLiftTranslation K + TiltedIsing.unitVec i)
        simp only [sosMixedLiftTranslateConfiguration_apply] at hq
        have hcoord : c + TiltedIsing.unitVec i - sosMixedLiftTranslation K =
            c - sosMixedLiftTranslation K + TiltedIsing.unitVec i := by abel
        rw [hcoord] at hq
        exact hq.1
      · rw [sosMixedLiftTranslateConfiguration_apply] at hq
        exact hq.2
    · apply Prod.ext
      · apply Prod.ext
        · simp [sosMixedTranslateOrientedFace, sosMixedLiftTranslation]
        · rfl
      · rfl

/-- Projection to the fixed diagonal torus commutes with a diagonal lift translation, so
quotient tile labels and the pattern `P` stay unchanged. -/
theorem sosMixedProjectPeriodicTile_diagonal (n Θ₁ Θ₂ : ℕ+)
    (K : ℤ) (e : HexVertex × HexVertex) :
    projectPeriodicTile n Θ₁ Θ₂
        (translatedEdge (diagProj (sosMixedLiftTranslation K)) e) =
      projectPeriodicTile n Θ₁ Θ₂ e := by
  have hzero : translatedEdge (0, 0) e = e := by
    ext <;> simp [translatedEdge, translateHex, Prod.add_def]
  rw [sosMixedLiftTranslation_diagProj, hzero]

/-- The reference action has inverse `τ₋K`; periodic-carrier certificates are
propositional, so extensionality reduces this round trip to the configuration shift. -/
theorem sosMixedLiftTranslateReference_inverse {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    sosMixedLiftTranslateReference (-K) (sosMixedLiftTranslateReference K φ) = φ := by
  apply Subtype.ext
  exact sosMixedLiftTranslateConfiguration_inverse K φ.1

