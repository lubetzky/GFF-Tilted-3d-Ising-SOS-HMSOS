-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceCommonRoot
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBandReweighting
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion

/-! # Common-root pushforward for the perturbed interface weights

The support equivalence required by `prop:physical-interface-law#sampling-stationarity`
is `physicalInterface_commonRootHistoryEquiv` (the proof of Proposition 6.19 [`prop:physical-interface-law`]).  This module
pushes the actual rooted atom weights through that equivalence and records the
vertical translation followed by physical rerooting.  It does not identify the
unformalized diagonal history measure or prove the common-volume strip count.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Translate every cube of a spin configuration by the same physical vector
(the proof of Proposition 6.19 [`prop:physical-interface-law`]). The sign convention agrees with
`physicalHmsosTranslate`. -/
def physicalInterfaceCubeTranslate (v : Cube) (σ : Cube → Bool) : Cube → Bool :=
  fun c => σ (c - v)

private theorem physicalInterfaceColorPath_translate {σ : Cube → Bool} (v : Cube)
    (b : Bool) {a d : Cube}
    (hpath : Relation.ReflTransGen
      (fun x y => σ x = b ∧ σ y = b ∧ TiltedIsing.StarAdj x y) a d) :
    Relation.ReflTransGen
      (fun x y => physicalInterfaceCubeTranslate v σ x = b ∧
        physicalInterfaceCubeTranslate v σ y = b ∧ TiltedIsing.StarAdj x y)
      (a + v) (d + v) := by
  induction hpath with
  | refl => exact .refl
  | @tail a d hpath hstep ih =>
      exact Relation.ReflTransGen.tail ih ⟨by
        simpa [physicalInterfaceCubeTranslate, sub_add_cancel] using hstep.1,
        by simpa [physicalInterfaceCubeTranslate, sub_add_cancel] using hstep.2.1,
        by
          rcases hstep.2.2 with ⟨hne, hdist⟩
          refine ⟨?_, ?_⟩
          · intro he
            apply hne
            exact add_right_cancel he
          · have h₁ : (a + v).1 - (d + v).1 = a.1 - d.1 := by
              simp [Prod.add_def]
            have h₂ : (a + v).2.1 - (d + v).2.1 = a.2.1 - d.2.1 := by
              simp [Prod.add_def]
            have h₃ : (a + v).2.2 - (d + v).2.2 = a.2.2 - d.2.2 := by
              simp [Prod.add_def]
            rw [h₁, h₂, h₃]
            exact hdist⟩

theorem physicalInterface_planeNoBubble_translate {σ : Cube → Bool} (h : PlaneNoBubble σ)
    (v : Cube) : PlaneNoBubble (physicalInterfaceCubeTranslate v σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases h.1 (x - (v.1, v.2.1)) with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    refine ⟨⟨L + v.2.2, ?_⟩, ⟨R + v.2.2, ?_⟩⟩
    · intro z hz
      have hz' : z - v.2.2 < L := by omega
      have := hL (z - v.2.2) hz'
      change σ (x.1 - v.1, x.2 - v.2.1, z - v.2.2) = true at this
      change σ ((x.1, x.2, z) - v) = true
      have hcoord : ((x.1, x.2, z) - v) =
          (x.1 - v.1, x.2 - v.2.1, z - v.2.2) := by
        ext <;> simp [Prod.sub_def]
      rw [hcoord]
      exact this
    · intro z hz
      have hz' : R ≤ z - v.2.2 := by omega
      have := hR (z - v.2.2) hz'
      change σ (x.1 - v.1, x.2 - v.2.1, z - v.2.2) = false at this
      change σ ((x.1, x.2, z) - v) = false
      have hcoord : ((x.1, x.2, z) - v) =
          (x.1 - v.1, x.2 - v.2.1, z - v.2.2) := by
        ext <;> simp [Prod.sub_def]
      rw [hcoord]
      exact this
  · intro c hc
    obtain ⟨d, hp, ht⟩ := h.2.1 (c - v) (by simpa [physicalInterfaceCubeTranslate] using hc)
    have hpath : OccupiedPath (physicalInterfaceCubeTranslate v σ) c (d+v) := by
      simpa [OccupiedPath, Prod.add_def] using physicalInterfaceColorPath_translate v true hp
    refine ⟨d + v, hpath, ?_⟩
    rcases ht with ⟨x, L, h₁, h₂, h₃, h₄⟩
    refine ⟨x + (v.1,v.2.1), L + v.2.2, ?_, ?_, ?_, ?_⟩
    · simp [Prod.add_def, h₁]
    · simp [Prod.add_def, h₂]
    · simp [Prod.add_def] <;> omega
    · intro z hz
      have hz' : z - v.2.2 < L := by omega
      have hval := h₄ (z - v.2.2) hz'
      simpa [physicalInterfaceCubeTranslate, Prod.sub_def, Prod.add_def] using hval
  · intro c hc
    obtain ⟨d, hp, ht⟩ := h.2.2 (c - v) (by simpa [physicalInterfaceCubeTranslate] using hc)
    have hpath : VacantPath (physicalInterfaceCubeTranslate v σ) c (d+v) := by
      simpa [VacantPath, Prod.add_def] using physicalInterfaceColorPath_translate v false hp
    refine ⟨d + v, hpath, ?_⟩
    rcases ht with ⟨x, R, h₁, h₂, h₃, h₄⟩
    refine ⟨x + (v.1,v.2.1), R + v.2.2, ?_, ?_, ?_, ?_⟩
    · simp [Prod.add_def, h₁]
    · simp [Prod.add_def, h₂]
    · simp [Prod.add_def] <;> omega
    · intro z hz
      have hz' : R ≤ z - v.2.2 := by omega
      have hval := h₄ (z - v.2.2) hz'
      simpa [physicalInterfaceCubeTranslate, Prod.sub_def, Prod.add_def] using hval

/-- Every physical spatial translate remains an actual unbounded bubble-free
interface (the proof of Proposition 6.19 [`prop:physical-interface-law`]). The slab is enlarged only
to witness membership; the spin is changed by exactly the requested translation. -/
noncomputable def physicalInterfaceCubeTranslateAction {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    UnboundedBubbleFreeInterface n Θ₁ Θ₂ := by
  let N := I.2.choose
  have hN := I.2.choose_spec.1
  have hNB := I.2.choose_spec.2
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
  have hmem : physicalInterfaceCubeTranslate v I.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N' := by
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
      · change I.1 ((c.1 + ((n : ℕ) : ℤ), c.2.1,
          c.2.2 - ((Θ₁ : ℕ) : ℤ)) - v) = I.1 (c-v)
        rw [hcoord₁]
        simpa [Prod.add_def, sub_eq_add_neg] using hp.1
      · change I.1 ((c.1, c.2.1 + ((n : ℕ) : ℤ),
          c.2.2 - ((Θ₂ : ℕ) : ℤ)) - v) = I.1 (c-v)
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
  have hplane := interfaceBubbleFree_planeNoBubble N I.1 hN hNB
  have hplane' := physicalInterface_planeNoBubble_translate hplane v
  have hnb' : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N'
      (physicalInterfaceCubeTranslate v I.1) :=
    interfacePlaneNoBubble_to_isBubbleFree hmem hplane'
  exact ⟨physicalInterfaceCubeTranslate v I.1, ⟨N', hmem, hnb'⟩⟩

@[simp] theorem physicalInterfaceCubeTranslateAction_val {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    (physicalInterfaceCubeTranslateAction v I).1 =
      physicalInterfaceCubeTranslate v I.1 := rfl

/-- The actual perturbed rooted weight on a common-rooted SOS history and its
complete unbounded interface fiber.  The carrier is the equivalence from
the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceCommonRootWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) : ℝ≥0∞ :=
  interfacePerturbedWeight U β hn φ hφ
    ((physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1

/-- The rooted interface atom law pushed to the common-root carrier.  It uses
the same full partition as the physical rooted law. -/
def physicalInterfaceCommonRootProbability {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) : ℝ≥0∞ :=
  physicalInterfaceCommonRootWeight U β hn φ hφ P /
    physicalInterfaceRootPartitionENN U β hn φ hφ

/-- The complete interface-fiber weight over a specified horizontal-face-rooted
SOS history.  This is the conditional fiber partition used in the disintegration
of the common-root joint weight (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
def physicalInterfaceCommonRootFiberPartition {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (S : PhysicalSosPalmSection n Θ₁ Θ₂) : ℝ≥0∞ :=
  ∑' I : UnboundedInterfaceSosFiber
      (physicalSosRootCylinder ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)),
    physicalInterfaceCommonRootWeight U β hn φ hφ ⟨S, I⟩

/-- The interface-fiber weight after dividing out the physical SOS atom
weight.  Thus the product of this weight with the SOS atom weight is the
actual joint interface weight on the common-root carrier.  The definition
uses the actual source Boltzmann weight on the whole fiber. -/
def physicalInterfaceCommonRootRelativeFiberWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) : ℝ≥0∞ :=
  physicalInterfaceCommonRootWeight U β hn φ hφ P /
    ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
      ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1))

/-- The conditional fiber partition relative to the physical SOS law. -/
def physicalInterfaceCommonRootRelativeFiberPartition {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (S : PhysicalSosPalmSection n Θ₁ Θ₂) : ℝ≥0∞ :=
  ∑' I : UnboundedInterfaceSosFiber
      (physicalSosRootCylinder ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)),
    physicalInterfaceCommonRootRelativeFiberWeight U β hn φ hφ ⟨S, I⟩

/-- The common-root partition sum is the rooted partition sum reindexed by
the common-root equivalence.  No finiteness premise is used. -/
theorem physicalInterfaceCommonRoot_partition_eq {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
      physicalInterfaceCommonRootWeight U β hn φ hφ P) =
      physicalInterfaceRootPartitionENN U β hn φ hφ := by
  let e := physicalInterface_commonRootHistoryEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  calc
    _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceCommonRootWeight U β hn φ hφ (e I) := by
          exact (e.tsum_eq
            (physicalInterfaceCommonRootWeight U β hn φ hφ)).symm
    _ = physicalInterfaceRootPartitionENN U β hn φ hφ := by
          apply tsum_congr
          intro I
          simp [physicalInterfaceCommonRootWeight, e]

/-- Tonelli disintegration of the common-root joint partition into the SOS
history marginal weights and the full conditional interface fibers. -/
theorem physicalInterfaceCommonRoot_partition_decomposition {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
      physicalInterfaceCommonRootWeight U β hn φ hφ P) =
      ∑' S : PhysicalSosPalmSection n Θ₁ Θ₂,
        physicalInterfaceCommonRootFiberPartition U β hn φ hφ S := by
  change (∑' P : Σ S : PhysicalSosPalmSection n Θ₁ Θ₂,
      UnboundedInterfaceSosFiber
        (physicalSosRootCylinder ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)),
        physicalInterfaceCommonRootWeight U β hn φ hφ P) =
    ∑' S : PhysicalSosPalmSection n Θ₁ Θ₂,
      ∑' I : UnboundedInterfaceSosFiber
        (physicalSosRootCylinder ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)),
        physicalInterfaceCommonRootWeight U β hn φ hφ ⟨S, I⟩
  exact ENNReal.tsum_sigma' _

/-- The joint atom weight is the physical SOS atom weight times its relative
interface-fiber weight.  The denominator is a positive finite exponential,
so this is an exact factorization, not an added probabilistic premise. -/
theorem physicalInterfaceCommonRoot_jointWeight_factorization {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
      ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1)) *
        physicalInterfaceCommonRootRelativeFiberWeight U β hn φ hφ P =
      physicalInterfaceCommonRootWeight U β hn φ hφ P := by
  unfold physicalInterfaceCommonRootRelativeFiberWeight
  have hbase : 0 < ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
      ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1)) := by
    rw [physicalSosAtomWeight]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact ENNReal.mul_div_cancel hbase.ne' ENNReal.ofReal_ne_top

/-- The normalized common-root atom has the SOS Boltzmann factor and the
relative interface-fiber factor.  This is the atomwise sampling-law
factorization on the carrier from the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceCommonRoot_probability_factorization {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    physicalInterfaceCommonRootProbability U β hn φ hφ P =
      (ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
        ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P.1)) *
        physicalInterfaceCommonRootRelativeFiberWeight U β hn φ hφ P) /
        physicalInterfaceRootPartitionENN U β hn φ hφ := by
  unfold physicalInterfaceCommonRootProbability
  rw [← physicalInterfaceCommonRoot_jointWeight_factorization U β hn φ hφ P]

/-- Disintegrate the common-root partition into the physical SOS law's
unnormalized atom weights and the conditional relative interface-fiber
partitions.  This is the weighted sampling identity on the common-root
carrier. -/
theorem physicalInterfaceCommonRoot_physicalSosFiber_disintegration {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    (∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
      physicalInterfaceCommonRootWeight U β hn φ hφ P) =
      ∑' S : PhysicalSosPalmSection n Θ₁ Θ₂,
        ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
          ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)) *
        physicalInterfaceCommonRootRelativeFiberPartition U β hn φ hφ S := by
  change (∑' P : Σ S : PhysicalSosPalmSection n Θ₁ Θ₂,
      UnboundedInterfaceSosFiber
        (physicalSosRootCylinder ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)),
      physicalInterfaceCommonRootWeight U β hn φ hφ P) = _
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro S
  calc
    _ = ∑' I : UnboundedInterfaceSosFiber
          (physicalSosRootCylinder ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)),
          ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
            ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)) *
            physicalInterfaceCommonRootRelativeFiberWeight U β hn φ hφ ⟨S, I⟩ := by
          apply tsum_congr
          intro I
          exact (physicalInterfaceCommonRoot_jointWeight_factorization
            U β hn φ hφ ⟨S, I⟩).symm
    _ = ENNReal.ofReal (physicalSosAtomWeight β n Θ₁ Θ₂
          ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm S)) *
        physicalInterfaceCommonRootRelativeFiberPartition U β hn φ hφ S :=
          ENNReal.tsum_mul_left

/-- The rooted interface mass pushed through the common-root equivalence has
the same unnormalized expectation for every nonnegative ENNReal observable.
This is the countable-atom sampling identity underlying the common-root law. -/
theorem physicalInterfaceCommonRoot_sampling_identity {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞) :
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      interfacePerturbedWeight U β hn φ hφ I.1 *
        g (physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I)) =
      ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootWeight U β hn φ hφ P * g P := by
  let e := physicalInterface_commonRootHistoryEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  let f : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞ := fun P =>
    physicalInterfaceCommonRootWeight U β hn φ hφ P * g P
  calc
    _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, f (e I) := by
          apply tsum_congr
          intro I
          simp [f, physicalInterfaceCommonRootWeight, e]
    _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂, f P := e.tsum_eq f
    _ = _ := by rfl

/-- Exact equality of atom probabilities under the common-root equivalence.
This is the normalized sampling-law identity for the rooted interface law. -/
theorem physicalInterfaceCommonRoot_probability_pushforward {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceCommonRootProbability U β hn φ hφ
      (physicalInterface_commonRootHistoryEquiv
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I) =
      physicalInterfaceRootProbability U β hn φ hφ I := by
  simp [physicalInterfaceCommonRootProbability, physicalInterfaceCommonRootWeight,
    physicalInterfaceRootProbability]

/-- The normalized physical rooted expectation is preserved by the common-root
pushforward for every nonnegative observable. -/
theorem physicalInterfaceCommonRoot_probability_expectation {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (g : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞) :
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
      physicalInterfaceRootProbability U β hn φ hφ I *
        g (physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I)) =
      ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
        physicalInterfaceCommonRootProbability U β hn φ hφ P * g P := by
  let e := physicalInterface_commonRootHistoryEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  let f : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → ℝ≥0∞ := fun P =>
    physicalInterfaceCommonRootProbability U β hn φ hφ P * g P
  calc
    _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, f (e I) := by
          apply tsum_congr
          intro I
          simp only [f]
          rw [← physicalInterfaceCommonRoot_probability_pushforward
            U β hn φ hφ I]
    _ = ∑' P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂, f P := e.tsum_eq f
    _ = _ := rfl

/-- Translate an interface vertically and then return it to its physical root.
The resulting rooted interface is unchanged (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfaceRoot_verticalReroot_eq {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceRootOf (physicalInterfaceVerticalAction k I.1) = I := by
  rw [physicalInterfaceRootOf_action, physicalInterfaceRootOf_root]

/-- The common-root representative is invariant under physical vertical
translation followed by common rerooting.  This is the vertical-translation
stationarity clause for the rooted common-root carrier. -/
theorem physicalInterfaceCommonRoot_verticalStationary {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceCommonRootWeight U β hn φ hφ
        ((physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
          (physicalInterfaceRootOf (physicalInterfaceVerticalAction k
            ((physicalInterface_commonRootHistoryEquiv
              (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1))) =
      physicalInterfaceCommonRootWeight U β hn φ hφ P := by
  have hroot : physicalInterfaceRootOf (physicalInterfaceVerticalAction k
      ((physicalInterface_commonRootHistoryEquiv
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1) =
        (physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P :=
    physicalInterfaceRoot_verticalReroot_eq _ k
  rw [hroot]
  simp [physicalInterfaceCommonRootWeight]

/-- The normalized common-root probability is stationary under physical vertical
translation followed by rerooting (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem physicalInterfaceCommonRoot_probability_verticalStationary {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (k : ℤ) :
    physicalInterfaceCommonRootProbability U β hn φ hφ
        ((physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
          (physicalInterfaceRootOf (physicalInterfaceVerticalAction k
            ((physicalInterface_commonRootHistoryEquiv
              (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P).1))) =
      physicalInterfaceCommonRootProbability U β hn φ hφ P := by
  unfold physicalInterfaceCommonRootProbability
  rw [physicalInterfaceCommonRoot_verticalStationary]

/-! **Statements — common-root proof ingredients for
`prop:physical-interface-law#sampling-stationarity`**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

`physicalInterfaceCommonRoot_partition_eq`:

* Fixed torus, perturbation, and weight parameters: `U β hn φ hφ`.
* Common-rooted history carrier: the tsum domain
  `PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂`.
* Rooted partition: the right side `physicalInterfaceRootPartitionENN ...`.
* Equality: the theorem conclusion, by reindexing through
  `physicalInterface_commonRootHistoryEquiv`.

`physicalInterfaceCommonRoot_sampling_identity`:

* Rooted physical interface: the sum domain `PhysicalInterfaceRoot ...`.
* Matching SOS history and actual interface fiber: the value of the common-root
  equivalence in the observable argument.
* Sampling identity: equality of the rooted and common-root unnormalized
  observable sums.
* No measurable diagonal-law object is supplied by the cited source lines;
  this is the exact discrete pushforward identity on the stated carriers.

`physicalInterfaceCommonRoot_probability_pushforward`:

* Rooted interface atom: `I` in the right side.
* Common-root image: the argument of the left-side probability.
* Same normalized mass: the equality of atom probabilities in the conclusion.

`physicalInterfaceCommonRoot_probability_expectation`:

* Rooted interface law and observable: the first tsum over `I`.
* Common-rooted physical joint carrier: the second tsum over `P`.
* Equality of normalized expectations: the conclusion, by atomwise
  normalization and equivalence reindexing.

`physicalInterfaceCommonRoot_partition_decomposition`:

* SOS horizontal-face-rooted history: the outer sum over
  `PhysicalSosPalmSection n Θ₁ Θ₂`.
* Full matching interface fiber: the summand
  `physicalInterfaceCommonRootFiberPartition ... S`.
* Joint partition factorization: the equality by Tonelli for the dependent
  sigma carrier.

`physicalInterfaceCommonRoot_jointWeight_factorization`:

* Physical SOS atom weight: the first factor in the conclusion, evaluated at
  the SOS root corresponding to the horizontal-face section.
* Conditional interface-fiber weight: the second factor, defined as the
  actual joint weight divided by that positive SOS atom weight.
* Joint atom identity: the conclusion equates their product with the actual
  common-root interface weight.

`physicalInterfaceCommonRoot_probability_factorization`:

* Physical SOS Boltzmann factor: the first factor in the numerator.
* Conditional interface-fiber factor: the second factor, defined from the
  actual interface weight relative to that SOS atom.
* Normalized common-root atom: the quotient by the physical rooted partition
  in the conclusion.

`physicalInterfaceCommonRoot_physicalSosFiber_disintegration`:

* Diagonal history with horizontal-face root: the outer tsum over
  `PhysicalSosPalmSection`.
* Physical SOS atom weight: the explicit factor in each outer summand.
* Interface fiber law: the relative fiber partition is the inner tsum over
  the full `UnboundedInterfaceSosFiber`.
* Equality of joint and disintegrated partition: the conclusion, by Tonelli
  and the atom factorization above.

`physicalInterfaceRoot_verticalReroot_eq`:

* Fixed rooted interface and physical vertical shift: `I k`.
* Translate and reroot: the left side `physicalInterfaceRootOf
  (physicalInterfaceVerticalAction k I.1)`.
* Common root: the right side `I`.

`physicalInterfaceCommonRoot_verticalStationary`:

* Common-rooted joint history and vertical translation: `P k`.
* Translate the interface coordinate and reroot: the nested left-side
  equivalence expression.
* Stationarity of the common-root representative's weight: the equality to the
  original common-root weight on the right.

`physicalInterfaceCommonRoot_probability_verticalStationary`:

* Common-root probability on the translated and rerooted representative: the
  left side of the conclusion.
* Original common-root probability: its right side; the atomwise stationarity
  follows from `physicalInterfaceCommonRoot_verticalStationary` with the same
  normalizing partition.

These are proof ingredients only. They do not assert the source horizontal-face
probability `n²/N₀` or stationarity under every physical translation.
-/

/-! **Statements — spatial-translation carrier helpers**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

`physicalInterfaceCubeTranslate`:

```lean
def physicalInterfaceCubeTranslate (v : Cube) (σ : Cube → Bool) : Cube → Bool
```

* Physical translation vector: `v`.
* Translated configuration: the function returned by the definition, with
  value `σ (c - v)` at every cube `c`.

`physicalInterface_planeNoBubble_translate`:

```lean
theorem physicalInterface_planeNoBubble_translate {σ : Cube → Bool}
    (h : PlaneNoBubble σ) (v : Cube) :
    PlaneNoBubble (physicalInterfaceCubeTranslate v σ)
```

* Source plane no-bubble clauses: `h` (vertical ends and occupied/vacant paths
  to the corresponding tails).
* Physical spatial shift: `v`.
* Preservation of the plane carrier: the conclusion.

`physicalInterfaceCubeTranslateAction`:

```lean
noncomputable def physicalInterfaceCubeTranslateAction {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    UnboundedBubbleFreeInterface n Θ₁ Θ₂
```

* Fixed torus periods: implicit `n Θ₁ Θ₂`.
* Physical spatial translation: `v`.
* Actual unbounded bubble-free interface: `I` and the returned subtype.
  Its cutoff witness is enlarged only for carrier membership.

`physicalInterfaceCubeTranslateAction_val`:

```lean
@[simp] theorem physicalInterfaceCubeTranslateAction_val {n Θ₁ Θ₂ : ℕ+}
    (v : Cube) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    (physicalInterfaceCubeTranslateAction v I).1 =
      physicalInterfaceCubeTranslate v I.1
```

* Translation action: `v` on `I`.
* Underlying spin after the action: the equality in the conclusion.

These carrier helpers do not prove invariance of the area-plus-contact weight
under arbitrary spatial shifts or the full stationarity node.
-/

end
end TiltedIsing.Impl.Transfer
