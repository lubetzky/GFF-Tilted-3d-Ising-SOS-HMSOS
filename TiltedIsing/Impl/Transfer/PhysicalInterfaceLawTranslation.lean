-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceJointLaw
public import TiltedIsing.Impl.Interface.ProjectionQuotientArea
import Mathlib.Tactic

/-! # Full physical translation covariance for the interface law

The common-root sampling and stationarity statement in
the proof of Proposition 6.19 [`prop:physical-interface-law`], uses physical translations in all
three coordinates. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

private theorem interfaceQuotientSpin_cubeTranslate
    {n Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
    (v : Cube) (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    interfaceQuotientSpin
      (physicalInterfaceCubeTranslateAction v I).periodicSurface (q + QuotientAddGroup.mk v) =
        interfaceQuotientSpin I.periodicSurface q := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_add, interfaceQuotientSpin_mk, interfaceQuotientSpin_mk]
  simp [physicalInterfaceCubeTranslateAction_val, physicalInterfaceCubeTranslate,
    UnboundedBubbleFreeInterface.periodicSurface, sub_add_cancel]

private theorem physicalInterface_cubeTranslate_quotientFaces
    {n Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    interfaceQuotientBondFaces (physicalInterfaceCubeTranslateAction v I).periodicSurface =
      (fun b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 =>
        (b.1 + QuotientAddGroup.mk v, b.2)) ''
        interfaceQuotientBondFaces I.periodicSurface := by
  let qv : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
    QuotientAddGroup.mk v
  let f : (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) →
      (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :=
    fun b => (b.1 + qv, b.2)
  ext b
  rcases b with ⟨q, i⟩
  change (interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface q ≠
      interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface
        (q + interfaceQuotientSteps i)) ↔
    ∃ b ∈ interfaceQuotientBondFaces I.periodicSurface, f b = (q, i)
  constructor
  · intro hb
    refine ⟨(q - qv, i), ?_, ?_⟩
    · change interfaceQuotientSpin I.periodicSurface (q - qv) ≠
        interfaceQuotientSpin I.periodicSurface ((q - qv) + interfaceQuotientSteps i)
      have hq : q = (q - qv) + qv := by simp
      have hqi : q + interfaceQuotientSteps i =
          ((q - qv) + interfaceQuotientSteps i) + qv := by abel
      have hs₁ : interfaceQuotientSpin
          (physicalInterfaceCubeTranslateAction v I).periodicSurface q =
          interfaceQuotientSpin I.periodicSurface (q-qv) := by
        calc
          _ = interfaceQuotientSpin
              (physicalInterfaceCubeTranslateAction v I).periodicSurface
                ((q-qv) + qv) := congrArg _ hq
          _ = _ := interfaceQuotientSpin_cubeTranslate I v (q-qv)
      have hs₂ : interfaceQuotientSpin
          (physicalInterfaceCubeTranslateAction v I).periodicSurface
            (q + interfaceQuotientSteps i) =
          interfaceQuotientSpin I.periodicSurface
            ((q-qv) + interfaceQuotientSteps i) := by
        calc
          _ = interfaceQuotientSpin
              (physicalInterfaceCubeTranslateAction v I).periodicSurface
                (((q-qv) + interfaceQuotientSteps i) + qv) := congrArg _ hqi
          _ = _ := interfaceQuotientSpin_cubeTranslate I v
            ((q-qv)+interfaceQuotientSteps i)
      rw [hs₁, hs₂] at hb
      exact hb
    · apply Prod.ext
      · change (q - qv) + qv = q
        simp [qv]
      · rfl
  · rintro ⟨b, hb, himage⟩
    rcases b with ⟨q₀, i₀⟩
    have hq : q₀ + qv = q := congrArg Prod.fst himage
    have hi : i₀ = i := congrArg Prod.snd himage
    rw [← hq, ← hi]
    change interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface
        (q₀ + qv) ≠
      interfaceQuotientSpin (physicalInterfaceCubeTranslateAction v I).periodicSurface
        (q₀ + qv + interfaceQuotientSteps i₀)
    have hs₁ := interfaceQuotientSpin_cubeTranslate I v q₀
    have hstep : q₀ + qv + interfaceQuotientSteps i₀ =
        (q₀ + interfaceQuotientSteps i₀) + qv := by abel
    have hs₂ := interfaceQuotientSpin_cubeTranslate I v
      (q₀ + interfaceQuotientSteps i₀)
    rw [hs₁, hstep, hs₂]
    exact hb

private theorem physicalInterface_cubeTranslate_isingEnergy
    {n Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslateAction v I).1 =
      TiltedIsing.isingEnergy n I.1 := by
  have hσ := interfaceQuotientBondFaces_finite_area I.periodicSurface
  have hτ := interfaceQuotientBondFaces_finite_area
    (physicalInterfaceCubeTranslateAction v I).periodicSurface
  have hinj : Function.Injective
      (fun b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3 =>
        (b.1 + QuotientAddGroup.mk v, b.2)) := by
    intro b c h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hq : b.1 + QuotientAddGroup.mk v = c.1 + QuotientAddGroup.mk v := h₁
    exact Prod.ext (add_right_cancel hq) h₂
  calc
    TiltedIsing.isingEnergy n (physicalInterfaceCubeTranslateAction v I).1 =
        (interfaceQuotientBondFaces
          (physicalInterfaceCubeTranslateAction v I).periodicSurface).ncard := by
            simpa only [UnboundedBubbleFreeInterface.periodicSurface] using hτ.2.symm
    _ = (interfaceQuotientBondFaces I.periodicSurface).ncard := by
          rw [physicalInterface_cubeTranslate_quotientFaces]
          exact Set.ncard_image_of_injective _ hinj
    _ = TiltedIsing.isingEnergy n I.1 := by
          simpa only [UnboundedBubbleFreeInterface.periodicSurface] using hσ.2

private theorem orientedReferenceFaces_cubeTranslate
    (σ : Cube → Bool) (v : Cube) :
    orientedReferenceFaces (physicalInterfaceCubeTranslate v σ) =
      (fun q : OrientedReferenceFace => ((q.1.1 + v, q.1.2), q.2)) ''
        orientedReferenceFaces σ := by
  ext q
  rcases q with ⟨⟨c, i⟩, b⟩
  simp only [orientedReferenceFaces, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hdis, hspin⟩
    refine ⟨(((c - v, i), b)), ⟨?_, ?_⟩, ?_⟩
    · have hc : c + TiltedIsing.unitVec i - v =
          (c - v) + TiltedIsing.unitVec i := by abel
      change σ (c - v) ≠ σ (c + TiltedIsing.unitVec i - v) at hdis
      rw [hc] at hdis
      exact hdis
    · change σ (c - v) = b at hspin
      exact hspin
    · apply Prod.ext
      · apply Prod.ext
        · simp [Prod.add_def, Prod.sub_def]
        · rfl
      · rfl
  · rintro ⟨r, hr, heq⟩
    rcases r with ⟨⟨d, j⟩, b₀⟩
    rcases hr with ⟨hdis, hspin⟩
    change (((d + v, j), b₀)) = (((c, i), b)) at heq
    have hcoord : d + v = c := congrArg (fun q : OrientedReferenceFace => q.1.1) heq
    have hdir : j = i := congrArg (fun q : OrientedReferenceFace => q.1.2) heq
    have hbit : b₀ = b := congrArg Prod.snd heq
    rw [← hcoord, ← hdir, ← hbit]
    constructor
    · have hc : (d + v) - v = d := by abel
      have hstep : (d + v) + TiltedIsing.unitVec j - v =
          d + TiltedIsing.unitVec j := by abel
      change σ ((d + v) - v) ≠ σ ((d + v) + TiltedIsing.unitVec j - v)
      rw [hc, hstep]
      exact hdis
    · have hc : (d + v) - v = d := by abel
      unfold physicalInterfaceCubeTranslate
      rw [hc]
      exact hspin

private theorem physicalInterface_cubeTranslate_contactFaces
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    interfacePhysicalContactFaces U hn M hM
        (physicalInterfaceCubeTranslateAction v I).periodicSurface =
      (interfacePhysicalContactFaces U hn M hM I.periodicSurface).map
        (U.contactPlaquetteEquiv (interfacePhysicalContactWorld U hn M) v).toEmbedding := by
  apply Finset.coe_injective
  simp only [Finset.coe_map, coe_interfacePhysicalContactFaces]
  rw [show (physicalInterfaceCubeTranslateAction v I).periodicSurface.1 =
      physicalInterfaceCubeTranslate v I.1 from rfl]
  simp only [interfaceQuotientFaces, Set.image_image]
  rw [orientedReferenceFaces_cubeTranslate]
  rw [Set.image_image]
  apply Set.image_congr
  intro q hq
  have h := physicalInterfacePlaquetteEquiv_translate U hn M hM q.1.1 v q.1.2
  simpa [quotientOrientedFace, Function.Embedding.coeFn_mk] using h.symm

/-- The actual area-plus-contact atom weight is invariant under physical
translations of the unbounded surface (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfacePerturbedWeight_cubeTranslate {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    interfacePerturbedWeight U β hn φ hφ (physicalInterfaceCubeTranslateAction v I) =
      interfacePerturbedWeight U β hn φ hφ I := by
  unfold interfacePerturbedWeight
  rw [physicalInterface_cubeTranslate_isingEnergy,
    physicalInterface_cubeTranslate_contactFaces]
  exact congrArg (fun x : ℝ => ENNReal.ofReal (Real.exp x))
    (congrArg (fun x : ℝ => -β * ((TiltedIsing.isingEnergy n I.1 : ℝ) -
      torusArea n Θ₁ Θ₂) + x) (interfaceContactEnergy_translate U β
        (interfacePhysicalContactWorld U hn φ) v
        (interfacePhysicalContactFaces U hn φ hφ I.periodicSurface)))

/-- Translate an already rooted interface horizontally and reapply the
physical root convention. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceHorizontalRootTranslate {n Θ₁ Θ₂ : ℕ+}
    (z : ℤ × ℤ) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    PhysicalInterfaceRoot n Θ₁ Θ₂ :=
  physicalInterfaceRootOf
    (physicalInterfaceCubeTranslateAction (z.1, z.2, 0) I.1)

/-- The rooted atom weight is unchanged by horizontal translation followed by
the physical rerooting. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfacePerturbedWeight_horizontalRootTranslate {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (z : ℤ × ℤ) :
    interfacePerturbedWeight U β hn φ hφ
      (physicalInterfaceHorizontalRootTranslate z I).1 =
    interfacePerturbedWeight U β hn φ hφ I.1 := by
  let J := physicalInterfaceCubeTranslateAction (z.1,z.2,0) I.1
  calc
    interfacePerturbedWeight U β hn φ hφ
        (physicalInterfaceHorizontalRootTranslate z I).1 =
      interfacePerturbedWeight U β hn φ hφ J := by
        change interfacePerturbedWeight U β hn φ hφ
          (physicalInterfaceVerticalAction (-physicalInterfaceRootHeight J) J) = _
        exact physicalInterfacePerturbedWeight_vertical U β hn φ hφ J
          (-physicalInterfaceRootHeight J)
    _ = interfacePerturbedWeight U β hn φ hφ I.1 := by
      exact physicalInterfacePerturbedWeight_cubeTranslate U β hn φ hφ I.1
        (z.1,z.2,0)

/-- Physical horizontal translations act on the common-root history carrier by
conjugating physical translation and rerooting through the equivalence.
This makes the section, all SOS stages, and the full interface fiber move
together. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceCommonRootHorizontalTranslate {n Θ₁ Θ₂ : ℕ+}
    (z : ℤ × ℤ) (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
  physicalInterface_commonRootHistoryEquiv
    (physicalInterfaceHorizontalRootTranslate z
      ((physicalInterface_commonRootHistoryEquiv
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P))

/-- The complete common-root physical joint atom weight is stationary under
horizontal translation with common rerooting. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceCommonRootWeight_horizontal_stationary {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (z : ℤ × ℤ) :
    physicalInterfaceCommonRootWeight U β hn φ hφ
        (physicalInterfaceCommonRootHorizontalTranslate z P) =
      physicalInterfaceCommonRootWeight U β hn φ hφ P := by
  simp [physicalInterfaceCommonRootWeight,
    physicalInterfaceCommonRootHorizontalTranslate,
    physicalInterfacePerturbedWeight_horizontalRootTranslate]

/-- The normalized joint atom law is stationary under physical horizontal
translation and common rerooting. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceCommonRootProbability_horizontal_stationary {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (z : ℤ × ℤ) :
    physicalInterfaceCommonRootProbability U β hn φ hφ
        (physicalInterfaceCommonRootHorizontalTranslate z P) =
      physicalInterfaceCommonRootProbability U β hn φ hφ P := by
  unfold physicalInterfaceCommonRootProbability
  rw [physicalInterfaceCommonRootWeight_horizontal_stationary]

end
end TiltedIsing.Impl.Transfer
